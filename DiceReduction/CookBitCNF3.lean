import DiceReduction.CookBitEncoding
import DiceReduction.CookBitStack

namespace DiceReduction.Cook.Bit

open DiceReduction.Encoding (unary)
open DiceReduction.Cook
open DiceReduction.Cook.Complexity (Bits Transduction)
open DRoutine

/-!
# Stage 3: Universal CNF-to-3CNF streaming transducer

This file constructs a concrete, machine-independent polynomial one-tape
`Transduction` `cnfTo3CNFTransduction : Transduction cnf3Bits` such that for
every numbered CNF `F : NumberedCNF`,

  `cnf3Bits (encodeCNF F) = encodeFormula (cnfTo3CNF F)`.
-/

namespace CNF3Stage

abbrev kCNF3 : Nat := 7
abbrev sIn   : Fin 7 := ⟨0, by decide⟩
abbrev sCur  : Fin 7 := ⟨1, by decide⟩
abbrev sSave : Fin 7 := ⟨2, by decide⟩
abbrev sNext : Fin 7 := ⟨3, by decide⟩
abbrev sVar  : Fin 7 := ⟨4, by decide⟩
abbrev sTmp  : Fin 7 := ⟨5, by decide⟩
abbrev sOut  : Fin 7 := ⟨6, by decide⟩

private theorem mset_val {k : Nat} (f : Fin k → A) (i j : Fin k) (v : A) :
    mset f i v j = if j.val = i.val then v else f j := by
  simp [mset, Fin.ext_iff]

private theorem initMem_val {k : Nat} (i j : Fin k) (x : Bits) :
    initMem i x j = if j.val = i.val then x.reverse else [] := by
  simp [initMem, mset, Fin.ext_iff]

attribute [local simp] mset_val initMem_val

private theorem within_final {k : Nat} {p : DRoutine k R} {m m' m'' : Mem k} {t : Nat} {r : R}
    (e : m' = m'') (h : p.Within m t r m'') : p.Within m t r m' := e.symm ▸ h

/-! ## Total bit-level specification matching Pass 1 and Pass 2 on all inputs -/

def skipUnarySpec : Bits → Bits × Bits
  | [] => ([], [])
  | false :: rest => ([false], rest)
  | true :: rest =>
      let (c, r) := skipUnarySpec rest
      (true :: c, r)

theorem skipUnarySpec_sum (bs : Bits) :
    (skipUnarySpec bs).1 ++ (skipUnarySpec bs).2 = bs := by
  induction bs with
  | nil => rfl
  | cons b tail ih =>
      cases b with
      | false => rfl
      | true => simp [skipUnarySpec, ih]

theorem skipUnarySpec_le (bs : Bits) : (skipUnarySpec bs).2.length ≤ bs.length := by
  have h := congrArg List.length (skipUnarySpec_sum bs)
  simp at h; omega

@[simp] theorem skipUnarySpec_unary (v : Nat) (tail : Bits) :
    skipUnarySpec (unary v ++ tail) = (unary v, tail) := by
  induction v with
  | zero => rfl
  | succ v ih =>
      simp only [unary, List.replicate_succ, List.cons_append, skipUnarySpec] at ih ⊢
      rw [ih]

def pass1ClauseAux : Nat → Bits → Nat × Bits × Bits
  | 0, bs => (0, [], bs)
  | _ + 1, [] => (0, [], [])
  | _ + 1, false :: rest => (0, [false], rest)
  | fuel + 1, true :: rest =>
      let p := skipUnarySpec rest
      match p.2 with
      | [] => (1, true :: p.1, [])
      | sign :: r2 =>
          let r := pass1ClauseAux fuel r2
          (r.1 + 1, true :: p.1 ++ sign :: r.2.1, r.2.2)

private theorem pass1ClauseAux_stable : ∀ (f1 f2 : Nat) (bs : Bits),
    bs.length < f1 → bs.length < f2 → pass1ClauseAux f1 bs = pass1ClauseAux f2 bs
  | 0, _, _, h1, _ => by omega
  | _, 0, _, _, h2 => by omega
  | f1 + 1, f2 + 1, [], _, _ => rfl
  | f1 + 1, f2 + 1, false :: _, _, _ => rfl
  | f1 + 1, f2 + 1, true :: rest, h1, h2 => by
      simp only [pass1ClauseAux]
      have hle := skipUnarySpec_le rest
      cases hr : (skipUnarySpec rest).2 with
      | nil => rfl
      | cons sign r2 =>
          rw [hr] at hle; simp at h1 h2 hle
          dsimp only
          rw [pass1ClauseAux_stable f1 f2 r2 (by omega) (by omega)]

def pass1ClauseSpec (bs : Bits) : Nat × Bits × Bits :=
  pass1ClauseAux (bs.length + 1) bs

@[simp] theorem pass1ClauseSpec_nil : pass1ClauseSpec [] = (0, [], []) := rfl
@[simp] theorem pass1ClauseSpec_false (rest : Bits) :
    pass1ClauseSpec (false :: rest) = (0, [false], rest) := rfl

theorem pass1ClauseSpec_true (rest : Bits) :
    pass1ClauseSpec (true :: rest) =
      match (skipUnarySpec rest).2 with
      | [] => (1, true :: (skipUnarySpec rest).1, [])
      | sign :: r2 =>
          let r := pass1ClauseSpec r2
          (r.1 + 1, true :: (skipUnarySpec rest).1 ++ sign :: r.2.1, r.2.2) := by
  unfold pass1ClauseSpec
  simp only [List.length_cons, pass1ClauseAux]
  have hle := skipUnarySpec_le rest
  cases hr : (skipUnarySpec rest).2 with
  | nil => rfl
  | cons sign r2 =>
      rw [hr] at hle; simp at hle
      dsimp only
      rw [pass1ClauseAux_stable (rest.length + 1) (r2.length + 1) r2 (by omega) (by omega)]

theorem pass1ClauseSpec_sum (bs : Bits) :
    (pass1ClauseSpec bs).2.1 ++ (pass1ClauseSpec bs).2.2 = bs := by
  suffices ∀ n (xs : Bits), xs.length ≤ n → (pass1ClauseSpec xs).2.1 ++ (pass1ClauseSpec xs).2.2 = xs from
    this bs.length bs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro xs hxs
      cases xs with
      | nil => rfl
      | cons _ _ => simp at hxs
  | succ n ih =>
      intro xs hxs
      cases xs with
      | nil => rfl
      | cons b rest =>
          cases b with
          | false => rfl
          | true =>
              rw [pass1ClauseSpec_true]
              have hs := skipUnarySpec_sum rest
              have hle := skipUnarySpec_le rest
              cases hr : (skipUnarySpec rest).2 with
              | nil =>
                  rw [hr, List.append_nil] at hs
                  simp [hs]
              | cons sign r2 =>
                  rw [hr] at hs hle; simp at hxs hle
                  have hrec := ih r2 (by omega)
                  simp only [List.cons_append, List.append_assoc, hrec]
                  exact congrArg (true :: ·) hs

theorem pass1ClauseSpec_le (bs : Bits) : (pass1ClauseSpec bs).2.2.length ≤ bs.length := by
  have h := congrArg List.length (pass1ClauseSpec_sum bs)
  simp at h; omega

@[simp] theorem pass1ClauseSpec_encodeClause {n : Nat} (c : List (Lit (Fin n))) (tail : Bits) :
    pass1ClauseSpec (encodeClause c ++ tail) = (c.length, encodeClause c, tail) := by
  induction c with
  | nil => simp [encodeClause, encodeLits]
  | cons l ls ih =>
      simp only [encodeClause, encodeLits_cons, List.cons_append, List.append_assoc, encodeLit] at ih ⊢
      rw [pass1ClauseSpec_true]
      simp only [skipUnarySpec_unary]
      have ih' : pass1ClauseSpec (encodeLits ls ++ false :: tail) = (ls.length, encodeLits ls ++ [false], tail) := by
        simpa [List.append_assoc] using ih
      simp [ih', List.append_assoc]

def pass1Aux : Nat → Bits → Nat × Bits × Bits
  | 0, bs => (0, [], bs)
  | _ + 1, [] => (0, [], [])
  | _ + 1, false :: rest => (0, [false], rest)
  | fuel + 1, true :: rest =>
      let c := pass1ClauseSpec rest
      let r := pass1Aux fuel c.2.2
      (1 + c.1 + r.1, true :: c.2.1 ++ r.2.1, r.2.2)

private theorem pass1Aux_stable : ∀ (f1 f2 : Nat) (bs : Bits),
    bs.length < f1 → bs.length < f2 → pass1Aux f1 bs = pass1Aux f2 bs
  | 0, _, _, h1, _ => by omega
  | _, 0, _, _, h2 => by omega
  | f1 + 1, f2 + 1, [], _, _ => rfl
  | f1 + 1, f2 + 1, false :: _, _, _ => rfl
  | f1 + 1, f2 + 1, true :: rest, h1, h2 => by
      simp only [pass1Aux]
      have hle := pass1ClauseSpec_le rest
      simp at h1 h2
      rw [pass1Aux_stable f1 f2 (pass1ClauseSpec rest).2.2 (by omega) (by omega)]

def pass1Spec (bs : Bits) : Nat × Bits × Bits :=
  pass1Aux (bs.length + 1) bs

@[simp] theorem pass1Spec_nil : pass1Spec [] = (0, [], []) := rfl
@[simp] theorem pass1Spec_false (rest : Bits) : pass1Spec (false :: rest) = (0, [false], rest) := rfl

theorem pass1Spec_true (rest : Bits) :
    pass1Spec (true :: rest) =
      let c := pass1ClauseSpec rest
      let r := pass1Spec c.2.2
      (1 + c.1 + r.1, true :: c.2.1 ++ r.2.1, r.2.2) := by
  unfold pass1Spec
  simp only [List.length_cons, pass1Aux]
  have hle := pass1ClauseSpec_le rest
  rw [pass1Aux_stable (rest.length + 1) ((pass1ClauseSpec rest).2.2.length + 1)
    (pass1ClauseSpec rest).2.2 (by omega) (by omega)]

theorem pass1Spec_sum (bs : Bits) :
    (pass1Spec bs).2.1 ++ (pass1Spec bs).2.2 = bs := by
  suffices ∀ n (xs : Bits), xs.length ≤ n → (pass1Spec xs).2.1 ++ (pass1Spec xs).2.2 = xs from
    this bs.length bs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro xs hxs; cases xs with
      | nil => rfl
      | cons _ _ => simp at hxs
  | succ n ih =>
      intro xs hxs; cases xs with
      | nil => rfl
      | cons b rest =>
          cases b with
          | false => rfl
          | true =>
              rw [pass1Spec_true]
              have h1 := pass1ClauseSpec_sum rest
              have hle := pass1ClauseSpec_le rest
              simp at hxs
              have hrec := ih (pass1ClauseSpec rest).2.2 (by omega)
              simp only [List.cons_append, List.append_assoc, hrec]
              exact congrArg (true :: ·) h1

theorem pass1Spec_consumed_le (bs : Bits) : (pass1Spec bs).2.1.length ≤ bs.length := by
  have h := congrArg List.length (pass1Spec_sum bs)
  simp at h; omega

@[simp] theorem pass1Spec_encodeClauses {n : Nat} (F : CNF (Fin n)) (tail : Bits) :
    pass1Spec (encodeClauses F ++ false :: tail) = (volume F, encodeClauses F ++ [false], tail) := by
  induction F with
  | nil => simp [encodeClauses]
  | cons c cs ih =>
      simp only [encodeClauses_cons, List.cons_append, List.append_assoc]
      rw [pass1Spec_true]
      simp only [pass1ClauseSpec_encodeClause, ih, volume_cons]
      refine Prod.ext (by omega) (Prod.ext ?_ rfl)
      simp [List.append_assoc]

/-! ### Pass 2 bit-level specification -/

def rawLit (v : Nat) (sign : Bool) : Bits := unary v ++ [sign]

def rawTriple (v1 : Nat) (s1 : Bool) (v2 : Nat) (s2 : Bool) (v3 : Nat) (s3 : Bool) : Bits :=
  true :: rawLit v1 s1 ++ rawLit v2 s2 ++ rawLit v3 s3

def pass2ClauseAux : Nat → Nat → Bits → Nat × Bits × Bits
  | 0, cur, bs => (cur + 1, rawTriple cur false cur false cur false, bs)
  | _ + 1, cur, [] => (cur + 1, rawTriple cur false cur false cur false, [])
  | _ + 1, cur, false :: rest => (cur + 1, rawTriple cur false cur false cur false, rest)
  | fuel + 1, cur, true :: rest =>
      let p := splitUnaryPrefix rest
      let sign := p.2.head?.getD false
      let r2 := p.2.tail
      let r := pass2ClauseAux fuel (cur + 1) r2
      (r.1, rawTriple cur false p.1 sign (cur + 1) true ++ r.2.1, r.2.2)

private theorem pass2ClauseAux_stable : ∀ (f1 f2 cur : Nat) (bs : Bits),
    bs.length < f1 → bs.length < f2 → pass2ClauseAux f1 cur bs = pass2ClauseAux f2 cur bs
  | 0, _, _, _, h1, _ => by omega
  | _, 0, _, _, _, h2 => by omega
  | f1 + 1, f2 + 1, _, [], _, _ => rfl
  | f1 + 1, f2 + 1, _, false :: _, _, _ => rfl
  | f1 + 1, f2 + 1, cur, true :: rest, h1, h2 => by
      simp only [pass2ClauseAux]
      have hle := splitUnaryPrefix_snd_le rest
      have htl : (splitUnaryPrefix rest).2.tail.length ≤ rest.length := by
        cases h2 : (splitUnaryPrefix rest).2 with
        | nil => simp
        | cons _ _ => rw [h2] at hle; simp at hle ⊢; omega
      simp at h1 h2
      rw [pass2ClauseAux_stable f1 f2 (cur + 1) (splitUnaryPrefix rest).2.tail (by omega) (by omega)]

def pass2ClauseSpec (cur : Nat) (bs : Bits) : Nat × Bits × Bits :=
  pass2ClauseAux (bs.length + 1) cur bs

@[simp] theorem pass2ClauseSpec_nil (cur : Nat) :
    pass2ClauseSpec cur [] = (cur + 1, rawTriple cur false cur false cur false, []) := rfl
@[simp] theorem pass2ClauseSpec_false (cur : Nat) (rest : Bits) :
    pass2ClauseSpec cur (false :: rest) = (cur + 1, rawTriple cur false cur false cur false, rest) := rfl

theorem pass2ClauseSpec_true (cur : Nat) (rest : Bits) :
    pass2ClauseSpec cur (true :: rest) =
      let p := splitUnaryPrefix rest
      let sign := p.2.head?.getD false
      let r2 := p.2.tail
      let r := pass2ClauseSpec (cur + 1) r2
      (r.1, rawTriple cur false p.1 sign (cur + 1) true ++ r.2.1, r.2.2) := by
  unfold pass2ClauseSpec
  simp only [List.length_cons, pass2ClauseAux]
  have hle := splitUnaryPrefix_snd_le rest
  have htl : (splitUnaryPrefix rest).2.tail.length ≤ rest.length := by
    cases h2 : (splitUnaryPrefix rest).2 with
    | nil => simp
    | cons _ _ => rw [h2] at hle; simp at hle ⊢; omega
  rw [pass2ClauseAux_stable (rest.length + 1) ((splitUnaryPrefix rest).2.tail.length + 1)
    (cur + 1) (splitUnaryPrefix rest).2.tail (by omega) (by omega)]

theorem pass2ClauseSpec_le (cur : Nat) (bs : Bits) :
    (pass2ClauseSpec cur bs).2.2.length ≤ bs.length := by
  suffices ∀ n cur (xs : Bits), xs.length ≤ n → (pass2ClauseSpec cur xs).2.2.length ≤ xs.length from
    this bs.length cur bs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro cur xs hxs; cases xs with
      | nil => simp
      | cons _ _ => simp at hxs
  | succ n ih =>
      intro cur xs hxs; cases xs with
      | nil => simp
      | cons b rest =>
          cases b with
          | false => simp
          | true =>
              rw [pass2ClauseSpec_true]
              have hle := splitUnaryPrefix_snd_le rest
              have htl : (splitUnaryPrefix rest).2.tail.length ≤ rest.length := by
                cases h2 : (splitUnaryPrefix rest).2 with
                | nil => simp
                | cons _ _ => rw [h2] at hle; simp at hle ⊢; omega
              simp at hxs
              have hrec := ih (cur + 1) (splitUnaryPrefix rest).2.tail (by omega)
              simp; omega

theorem pass2ClauseSpec_cur_le (cur : Nat) (bs : Bits) :
    (pass2ClauseSpec cur bs).1 + (pass2ClauseSpec cur bs).2.2.length ≤ cur + bs.length + 1 := by
  suffices ∀ n cur (xs : Bits), xs.length ≤ n →
      (pass2ClauseSpec cur xs).1 + (pass2ClauseSpec cur xs).2.2.length ≤ cur + xs.length + 1 from
    this bs.length cur bs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro cur xs hxs; cases xs with
      | nil => simp
      | cons _ _ => simp at hxs
  | succ n ih =>
      intro cur xs hxs; cases xs with
      | nil => simp
      | cons b rest =>
          cases b with
          | false => simp; omega
          | true =>
              rw [pass2ClauseSpec_true]
              have hle := splitUnaryPrefix_snd_le rest
              have htl : (splitUnaryPrefix rest).2.tail.length ≤ rest.length := by
                cases h2 : (splitUnaryPrefix rest).2 with
                | nil => simp
                | cons _ _ => rw [h2] at hle; simp at hle ⊢; omega
              simp at hxs
              have hrec := ih (cur + 1) (splitUnaryPrefix rest).2.tail (by omega)
              simp; omega

def pass2Aux : Nat → Nat → Bits → Bits
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | _ + 1, _, false :: _ => []
  | fuel + 1, cur, true :: rest =>
      let head := rawTriple cur true cur true cur true
      let cl := pass2ClauseSpec cur rest
      head ++ cl.2.1 ++ pass2Aux fuel cl.1 cl.2.2

private theorem pass2Aux_stable : ∀ (f1 f2 cur : Nat) (bs : Bits),
    bs.length < f1 → bs.length < f2 → pass2Aux f1 cur bs = pass2Aux f2 cur bs
  | 0, _, _, _, h1, _ => by omega
  | _, 0, _, _, _, h2 => by omega
  | f1 + 1, f2 + 1, _, [], _, _ => rfl
  | f1 + 1, f2 + 1, _, false :: _, _, _ => rfl
  | f1 + 1, f2 + 1, cur, true :: rest, h1, h2 => by
      simp only [pass2Aux]
      have hle := pass2ClauseSpec_le cur rest
      simp at h1 h2
      rw [pass2Aux_stable f1 f2 (pass2ClauseSpec cur rest).1 (pass2ClauseSpec cur rest).2.2
        (by omega) (by omega)]

def pass2Spec (cur : Nat) (bs : Bits) : Bits :=
  pass2Aux (bs.length + 1) cur bs

@[simp] theorem pass2Spec_nil (cur : Nat) : pass2Spec cur [] = [] := rfl
@[simp] theorem pass2Spec_false (cur : Nat) (rest : Bits) : pass2Spec cur (false :: rest) = [] := rfl

theorem pass2Spec_true (cur : Nat) (rest : Bits) :
    pass2Spec cur (true :: rest) =
      let head := rawTriple cur true cur true cur true
      let cl := pass2ClauseSpec cur rest
      head ++ cl.2.1 ++ pass2Spec cl.1 cl.2.2 := by
  unfold pass2Spec
  simp only [List.length_cons, pass2Aux]
  have hle := pass2ClauseSpec_le cur rest
  rw [pass2Aux_stable (rest.length + 1) ((pass2ClauseSpec cur rest).2.2.length + 1)
    (pass2ClauseSpec cur rest).1 (pass2ClauseSpec cur rest).2.2 (by omega) (by omega)]

def cnf3Bits (x : Bits) : Bits :=
  let (n, rest) := splitUnaryPrefix x
  let (vol, saved, _) := pass1Spec rest
  unary (n + vol) ++ pass2Spec n saved ++ [false]

/-! ### Exact agreement of `cnf3Bits` with `encodeFormula ∘ cnfTo3CNF` -/

private theorem encodeTriple_triple {N : Nat} (a b c : Lit (Fin N)) :
    true :: encodeTriple (triple a b c) = rawTriple a.1.val a.2 b.1.val b.2 c.1.val c.2 := by
  simp [encodeTriple, rawTriple, triple, encodeLit, rawLit, List.append_assoc]

theorem pass2ClauseSpec_encodeClause {n N : Nat} (hn : n ≤ N) (cur : Nat)
    (c : List (Lit (Fin n))) (h : cur + c.length < N) (tail : Bits) :
    pass2ClauseSpec cur (encodeClause c ++ tail) =
      (cur + c.length + 1, encodeTriples (chainLit hn cur c h), tail) := by
  induction c generalizing cur with
  | nil =>
      simp [encodeClause, encodeLits, chainLit, encodeTriples, encodeTriple_triple]
  | cons l ls ih =>
      simp only [encodeClause, encodeLits_cons, List.cons_append, List.append_assoc, encodeLit] at ih ⊢
      rw [pass2ClauseSpec_true]
      simp only [splitUnaryPrefix_unary_append, List.head?_cons, Option.getD_some, List.tail_cons]
      have hrec : pass2ClauseSpec (cur + 1) (encodeLits ls ++ false :: tail) =
          (cur + 1 + ls.length + 1, encodeTriples (chainLit hn (cur + 1) ls (by simp at h; omega)), tail) := by
        simpa [List.append_assoc] using ih (cur + 1) (by simp at h; omega)
      simp only [List.nil_append, List.append_assoc] at hrec ⊢
      rw [hrec]
      simp only [chainLit, encodeTriples_cons, encodeTriple_triple, flagFin_val, embedFin_val]
      refine Prod.ext (by simp; omega) (Prod.ext ?_ rfl)
      simp [rawTriple, List.append_assoc]

theorem pass2Spec_encodeClauses {n N : Nat} (hn : n ≤ N) (cur : Nat)
    (F : CNF (Fin n)) (h : cur + volume F ≤ N) :
    pass2Spec cur (encodeClauses F ++ [false]) = encodeTriples (cnfTo3Aux hn cur F h) := by
  induction F generalizing cur with
  | nil => simp [encodeClauses, cnfTo3Aux]
  | cons c cs ih =>
      simp only [encodeClauses_cons, List.cons_append, List.append_assoc]
      rw [pass2Spec_true]
      have hc : cur + c.length < N := by simp only [volume_cons] at h; omega
      have hcs : cur + c.length + 1 + volume cs ≤ N := by simp only [volume_cons] at h; omega
      rw [pass2ClauseSpec_encodeClause hn cur c hc (encodeClauses cs ++ [false])]
      simp only [cnfTo3Aux, encodeTriples_append, clauseTo3, encodeTriples_cons,
        encodeTriple_triple, flagFin_val, ih (cur + c.length + 1) hcs, List.append_assoc]

theorem cnf3Bits_encodeCNF (F : NumberedCNF) :
    cnf3Bits (encodeCNF F) = encodeFormula (cnfTo3CNF F) := by
  rcases F with ⟨n, cs⟩
  unfold cnf3Bits encodeCNF
  dsimp only
  rw [show unary n ++ encodeClauses cs ++ [false] = unary n ++ (encodeClauses cs ++ [false]) from
    List.append_assoc .., splitUnaryPrefix_unary_append]
  have hp1 := pass1Spec_encodeClauses cs []
  simp only [List.append_nil] at hp1
  rw [hp1]
  have hp2 := pass2Spec_encodeClauses (Nat.le_add_right n (volume cs)) n cs (Nat.le_refl _)
  rw [hp2]
  rfl

/-! ## Stack machine implementation of Pass 1 -/

private theorem rep_append_true (n : Nat) (xs : List Bool) :
    List.replicate n true ++ true :: xs = List.replicate (n + 1) true ++ xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, List.cons_append] at ih ⊢
      exact congrArg (true :: ·) ih

private theorem rep_add (a b : Nat) (x : Bool) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, Nat.succ_add, ih]

def popSave : DRoutine kCNF3 (Option Bool) :=
  bind (pop sCur) fun
    | none => pure none
    | some b => seq (push sSave b) (pure (some b))

private theorem within_popSave_nil {m : Mem kCNF3} (h : m sCur = []) :
    popSave.Within m 2 none m := by
  unfold popSave
  exact Within.bind (f := fun | none => pure none | some b => seq (push sSave b) (pure (some b)))
    (within_pop_nil sCur h) (within_pure none m)

private theorem within_popSave_cons {m : Mem kCNF3} {b : Bool} {bs : List Bool}
    (h : m sCur = b :: bs) :
    popSave.Within m 3 (some b) (mset (mset m sCur bs) sSave (b :: m sSave)) := by
  unfold popSave
  have h1 := within_pop_cons sCur h
  have hs : mset m sCur bs sSave = m sSave := by simp
  have h2 := within_push sSave b (mset m sCur bs)
  rw [hs] at h2
  exact Within.bind (f := fun | none => pure none | some b => seq (push sSave b) (pure (some b)))
    h1 (h2.seq (within_pure (some b) _))

def skipUnarySave : DRoutine kCNF3 Unit :=
  loop (bind popSave fun
    | some true => pure none
    | _ => pure (some ()))

private theorem within_skipUnarySave (m : Mem kCNF3) :
    skipUnarySave.Within m (4 * (skipUnarySpec (m sCur)).1.length + 3) ()
      (mset (mset m sCur (skipUnarySpec (m sCur)).2) sSave
        ((skipUnarySpec (m sCur)).1.reverse ++ m sSave)) := by
  let f : Option Bool → DRoutine kCNF3 (Option Unit) := fun
    | some true => pure none
    | _ => pure (some ())
  generalize hbs : m sCur = bs
  induction bs generalizing m with
  | nil =>
      have hstep : (bind popSave f).Within m 3 (some ()) m :=
        Within.bind (f := f) (within_popSave_nil hbs) (within_pure (some ()) m)
      have hmem : mset (mset m sCur []) sSave (m sSave) = m := by
        funext ⟨r, hr⟩; match r with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [hbs] <;> first | assumption | symm; assumption
        | _ + 7 => unfold kCNF3 at hr; omega
      simp [skipUnarySave, skipUnarySpec, f]
      apply within_final hmem
      simpa [skipUnarySave, skipUnarySpec, f] using Within.loop_done hstep
  | cons b tail ih =>
      cases b with
      | false =>
          have hstep : (bind popSave f).Within m 4 (some ()) (mset (mset m sCur tail) sSave (false :: m sSave)) :=
            Within.bind (f := f) (within_popSave_cons hbs) (within_pure (some ()) _)
          simpa [skipUnarySave, skipUnarySpec, f] using (Within.loop_done hstep).mono (by omega)
      | true =>
          let m1 := mset (mset m sCur tail) sSave (true :: m sSave)
          have hstep : (bind popSave f).Within m 4 none m1 :=
            Within.bind (f := f) (within_popSave_cons hbs) (within_pure none m1)
          have hrec := ih m1 (by simp [m1])
          have hcomb := Within.loop_more hstep hrec
          have hmem : mset (mset m1 sCur (skipUnarySpec tail).2) sSave
                ((skipUnarySpec tail).1.reverse ++ m1 sSave) =
              mset (mset m sCur (skipUnarySpec (true :: tail)).2) sSave
                ((skipUnarySpec (true :: tail)).1.reverse ++ m sSave) := by
            funext ⟨r, hr⟩; match r with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [m1, skipUnarySpec, List.append_assoc] <;> first | assumption | symm; assumption
            | _ + 7 => unfold kCNF3 at hr; omega
          rw [hmem] at hcomb
          exact hcomb.mono (by simp [skipUnarySpec]; omega)

def pass1ClauseR : DRoutine kCNF3 Unit :=
  loop (bind popSave fun
    | some true =>
        seq (push sOut true)
          (seq skipUnarySave
            (bind popSave fun _ => pure none))
    | _ => pure (some ()))

private theorem within_pass1ClauseR_aux : ∀ (fuel : Nat) (bs : Bits) (m : Mem kCNF3),
    bs.length ≤ fuel → m sCur = bs →
    pass1ClauseR.Within m (14 * (pass1ClauseSpec bs).2.1.length + 4) ()
      (mset (mset (mset m sCur (pass1ClauseSpec bs).2.2) sSave
        ((pass1ClauseSpec bs).2.1.reverse ++ m sSave)) sOut
        (List.replicate (pass1ClauseSpec bs).1 true ++ m sOut)) := by
  let f : Option Bool → DRoutine kCNF3 (Option Unit) := fun
    | some true =>
        seq (push sOut true)
          (seq skipUnarySave
            (bind popSave fun _ => pure none))
    | _ => pure (some ())
  intro fuel
  induction fuel with
  | zero =>
      intro bs m hlen hcur
      cases bs with
      | nil =>
          have hstep : (bind popSave f).Within m 3 (some ()) m :=
            Within.bind (f := f) (within_popSave_nil hcur) (within_pure (some ()) m)
          have hmem : mset (mset (mset m sCur []) sSave (m sSave)) sOut (m sOut) = m := by
            funext ⟨r, hr⟩; match r with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [hcur] <;> first | assumption | symm; assumption
            | _ + 7 => unfold kCNF3 at hr; omega
          simp [pass1ClauseR, f]
          apply within_final hmem
          simpa [pass1ClauseR, f] using (Within.loop_done hstep).mono (show 3 ≤ 4 by omega)
      | cons _ _ => simp at hlen
  | succ fuel ih =>
      intro bs m hlen hcur
      cases bs with
      | nil =>
          have hstep : (bind popSave f).Within m 3 (some ()) m :=
            Within.bind (f := f) (within_popSave_nil hcur) (within_pure (some ()) m)
          have hmem : mset (mset (mset m sCur []) sSave (m sSave)) sOut (m sOut) = m := by
            funext ⟨r, hr⟩; match r with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [hcur] <;> first | assumption | symm; assumption
            | _ + 7 => unfold kCNF3 at hr; omega
          simp [pass1ClauseR, f]
          apply within_final hmem
          simpa [pass1ClauseR, f] using (Within.loop_done hstep).mono (show 3 ≤ 4 by omega)
      | cons b rest =>
          cases b with
          | false =>
              have hstep : (bind popSave f).Within m 4 (some ())
                  (mset (mset m sCur rest) sSave (false :: m sSave)) :=
                Within.bind (f := f) (within_popSave_cons hcur) (within_pure (some ()) _)
              have hmem : mset (mset (mset m sCur rest) sSave (false :: m sSave)) sOut (m sOut) =
                  mset (mset m sCur rest) sSave (false :: m sSave) := by
                funext ⟨r, hr⟩; match r with
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp
                | _ + 7 => unfold kCNF3 at hr; omega
              simp [pass1ClauseR, f]
              apply within_final hmem
              simpa [pass1ClauseR, f] using (Within.loop_done hstep).mono (show 4 ≤ 18 by omega)
          | true =>
              let m1 := mset (mset m sCur rest) sSave (true :: m sSave)
              let m2 := mset m1 sOut (true :: m1 sOut)
              have hpop1 := within_popSave_cons hcur
              have hpush := within_push sOut true m1
              have hskip := within_skipUnarySave m2
              have hm2cur : m2 sCur = rest := by simp [m2, m1]
              rw [hm2cur] at hskip
              let cu := (skipUnarySpec rest).1
              let r1 := (skipUnarySpec rest).2
              let m3 := mset (mset m2 sCur r1) sSave (cu.reverse ++ m2 sSave)
              have hsu_le : r1.length ≤ rest.length := skipUnarySpec_le rest
              cases hr1 : r1 with
              | nil =>
                  have hpop2 := within_popSave_nil (m := m3) (by simp [m3, hr1])
                  have hstep : (bind popSave f).Within m (4 * cu.length + 10) none m3 := by
                    have hb := Within.bind (f := f) hpop1
                      (hpush.seq (hskip.seq (Within.bind (f := fun _ => pure none) hpop2 (within_pure none m3))))
                    exact hb.mono (by dsimp [cu]; omega)
                  have hnil : pass1ClauseR.Within m3 3 () m3 := by
                    have hs2 : (bind popSave f).Within m3 3 (some ()) m3 :=
                      Within.bind (f := f) (within_popSave_nil (by simp [m3, hr1])) (within_pure (some ()) m3)
                    exact Within.loop_done hs2
                  have hcomb := Within.loop_more hstep hnil
                  have hmem : m3 = mset (mset (mset m sCur (pass1ClauseSpec (true :: rest)).2.2) sSave
                      ((pass1ClauseSpec (true :: rest)).2.1.reverse ++ m sSave)) sOut
                      (List.replicate (pass1ClauseSpec (true :: rest)).1 true ++ m sOut) := by
                    rw [pass1ClauseSpec_true]
                    simp only [show (skipUnarySpec rest).2 = [] from hr1]
                    funext ⟨r, hr⟩; match r with
                    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [m3, m2, m1, cu, hr1, List.append_assoc] <;> first | assumption | symm; assumption
                    | _ + 7 => unfold kCNF3 at hr; omega
                  rw [hmem] at hcomb
                  refine hcomb.mono ?_
                  rw [pass1ClauseSpec_true]
                  simp only [show (skipUnarySpec rest).2 = [] from hr1, List.length_cons]
                  dsimp only [cu]; omega
              | cons sign r2 =>
                  simp at hlen
                  rw [hr1] at hsu_le; simp at hsu_le
                  have hpop2 := within_popSave_cons (m := m3) (b := sign) (bs := r2) (by simp [m3, hr1])
                  let m4 := mset (mset m3 sCur r2) sSave (sign :: m3 sSave)
                  have hstep : (bind popSave f).Within m (4 * cu.length + 11) none m4 := by
                    have hb := Within.bind (f := f) hpop1
                      (hpush.seq (hskip.seq (Within.bind (f := fun _ => pure none) hpop2 (within_pure none m4))))
                    exact hb.mono (by dsimp [cu]; omega)
                  have hrec := ih r2 m4 (by omega) (by simp [m4])
                  have hcomb := Within.loop_more hstep hrec
                  have hmem : mset (mset (mset m4 sCur (pass1ClauseSpec r2).2.2) sSave
                        ((pass1ClauseSpec r2).2.1.reverse ++ m4 sSave)) sOut
                        (List.replicate (pass1ClauseSpec r2).1 true ++ m4 sOut) =
                      mset (mset (mset m sCur (pass1ClauseSpec (true :: rest)).2.2) sSave
                        ((pass1ClauseSpec (true :: rest)).2.1.reverse ++ m sSave)) sOut
                        (List.replicate (pass1ClauseSpec (true :: rest)).1 true ++ m sOut) := by
                    rw [pass1ClauseSpec_true]
                    simp only [show (skipUnarySpec rest).2 = sign :: r2 from hr1]
                    funext ⟨r, hr⟩; match r with
                    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
                        simp [m4, m3, m2, m1, cu, rep_append_true, List.append_assoc]
                    | _ + 7 => unfold kCNF3 at hr; omega
                  rw [hmem] at hcomb
                  refine hcomb.mono ?_
                  rw [pass1ClauseSpec_true]
                  simp only [show (skipUnarySpec rest).2 = sign :: r2 from hr1,
                    List.length_cons, List.length_append]
                  dsimp only [cu]; omega

private theorem within_pass1ClauseR (bs : Bits) (m : Mem kCNF3) (hcur : m sCur = bs) :
    pass1ClauseR.Within m (14 * (pass1ClauseSpec bs).2.1.length + 4) ()
      (mset (mset (mset m sCur (pass1ClauseSpec bs).2.2) sSave
        ((pass1ClauseSpec bs).2.1.reverse ++ m sSave)) sOut
        (List.replicate (pass1ClauseSpec bs).1 true ++ m sOut)) :=
  within_pass1ClauseR_aux bs.length bs m (Nat.le_refl _) hcur

def pass1R : DRoutine kCNF3 Unit :=
  loop (bind popSave fun
    | some true => seq (push sOut true) (seq pass1ClauseR (pure none))
    | _ => pure (some ()))

private theorem within_pass1R_aux : ∀ (fuel : Nat) (bs : Bits) (m : Mem kCNF3),
    bs.length ≤ fuel → m sCur = bs →
    pass1R.Within m (14 * (pass1Spec bs).2.1.length + 9 * bs.length + 4) ()
      (mset (mset (mset m sCur (pass1Spec bs).2.2) sSave
        ((pass1Spec bs).2.1.reverse ++ m sSave)) sOut
        (List.replicate (pass1Spec bs).1 true ++ m sOut)) := by
  let f : Option Bool → DRoutine kCNF3 (Option Unit) := fun
    | some true => seq (push sOut true) (seq pass1ClauseR (pure none))
    | _ => pure (some ())
  intro fuel
  induction fuel with
  | zero =>
      intro bs m hlen hcur
      cases bs with
      | nil =>
          have hstep : (bind popSave f).Within m 3 (some ()) m :=
            Within.bind (f := f) (within_popSave_nil hcur) (within_pure (some ()) m)
          have hmem : mset (mset (mset m sCur []) sSave (m sSave)) sOut (m sOut) = m := by
            funext ⟨r, hr⟩; match r with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [hcur] <;> first | assumption | symm; assumption
            | _ + 7 => unfold kCNF3 at hr; omega
          simp [pass1R, f]
          apply within_final hmem
          simpa [pass1R, f] using (Within.loop_done hstep).mono (show 3 ≤ 4 by omega)
      | cons _ _ => simp at hlen
  | succ fuel ih =>
      intro bs m hlen hcur
      cases bs with
      | nil =>
          have hstep : (bind popSave f).Within m 3 (some ()) m :=
            Within.bind (f := f) (within_popSave_nil hcur) (within_pure (some ()) m)
          have hmem : mset (mset (mset m sCur []) sSave (m sSave)) sOut (m sOut) = m := by
            funext ⟨r, hr⟩; match r with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [hcur] <;> first | assumption | symm; assumption
            | _ + 7 => unfold kCNF3 at hr; omega
          simp [pass1R, f]
          apply within_final hmem
          simpa [pass1R, f] using (Within.loop_done hstep).mono (show 3 ≤ 4 by omega)
      | cons b rest =>
          cases b with
          | false =>
              have hstep : (bind popSave f).Within m 4 (some ())
                  (mset (mset m sCur rest) sSave (false :: m sSave)) :=
                Within.bind (f := f) (within_popSave_cons hcur) (within_pure (some ()) _)
              have hmem : mset (mset (mset m sCur rest) sSave (false :: m sSave)) sOut (m sOut) =
                  mset (mset m sCur rest) sSave (false :: m sSave) := by
                funext ⟨r, hr⟩; match r with
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp
                | _ + 7 => unfold kCNF3 at hr; omega
              simp [pass1R, f]
              apply within_final hmem
              simpa [pass1R, f] using (Within.loop_done hstep).mono (show 4 ≤ 14 + 9 * (rest.length + 1) + 4 by omega)
          | true =>
              let m1 := mset (mset m sCur rest) sSave (true :: m sSave)
              let m2 := mset m1 sOut (true :: m1 sOut)
              have hpop := within_popSave_cons hcur
              have hpush := within_push sOut true m1
              have hcl := within_pass1ClauseR rest m2 (by simp [m2, m1])
              let res := pass1ClauseSpec rest
              let m3 := mset (mset (mset m2 sCur res.2.2) sSave (res.2.1.reverse ++ m2 sSave))
                sOut (List.replicate res.1 true ++ m2 sOut)
              have hstep : (bind popSave f).Within m (14 * res.2.1.length + 9) none m3 := by
                have hb := Within.bind (f := f) hpop (hpush.seq (hcl.seq (within_pure none m3)))
                exact hb.mono (by dsimp [res]; omega)
              have hle : res.2.2.length ≤ rest.length := pass1ClauseSpec_le rest
              simp at hlen
              have hrec := ih res.2.2 m3 (by omega) (by simp [m3])
              have hcomb := Within.loop_more hstep hrec
              have hmem : mset (mset (mset m3 sCur (pass1Spec res.2.2).2.2) sSave
                    ((pass1Spec res.2.2).2.1.reverse ++ m3 sSave)) sOut
                    (List.replicate (pass1Spec res.2.2).1 true ++ m3 sOut) =
                  mset (mset (mset m sCur (pass1Spec (true :: rest)).2.2) sSave
                    ((pass1Spec (true :: rest)).2.1.reverse ++ m sSave)) sOut
                    (List.replicate (pass1Spec (true :: rest)).1 true ++ m sOut) := by
                rw [pass1Spec_true]
                funext ⟨r, hr⟩; match r with
                | 6 =>
                  have hm3o : m3 sOut = List.replicate (res.1 + 1) true ++ m sOut := by
                    simp [m3, m2, m1, rep_append_true]
                  simp only [mset_val, ↓reduceIte, hm3o, ← List.append_assoc, rep_add]
                  have heq : (pass1Spec res.2.2).1 + (res.1 + 1) = 1 + res.1 + (pass1Spec res.2.2).1 := by omega
                  rw [heq]
                | 0 | 1 | 2 | 3 | 4 | 5 =>
                  simp [m3, m2, m1, res, List.append_assoc]
                | _ + 7 => unfold kCNF3 at hr; omega
              rw [hmem] at hcomb
              refine hcomb.mono ?_
              rw [pass1Spec_true]
              simp only [List.length_cons, List.length_append]
              dsimp only [res] at hle ⊢
              omega

private theorem within_pass1R (bs : Bits) (m : Mem kCNF3) (hcur : m sCur = bs) :
    pass1R.Within m (14 * (pass1Spec bs).2.1.length + 9 * bs.length + 4) ()
      (mset (mset (mset m sCur (pass1Spec bs).2.2) sSave
        ((pass1Spec bs).2.1.reverse ++ m sSave)) sOut
        (List.replicate (pass1Spec bs).1 true ++ m sOut)) :=
  within_pass1R_aux bs.length bs m (Nat.le_refl _) hcur

/-! ## Stack machine implementation of Pass 2 -/

def readHeaderR : DRoutine kCNF3 Unit :=
  whileTrue sCur (seq (push sNext true) (push sOut true))

private theorem within_readHeaderR (bs : Bits) (m : Mem kCNF3) (hcur : m sCur = bs) :
    readHeaderR.Within m (4 * bs.length + 2) ()
      (mset (mset (mset m sCur (splitUnaryPrefix bs).2) sNext
        (List.replicate (splitUnaryPrefix bs).1 true ++ m sNext)) sOut
        (List.replicate (splitUnaryPrefix bs).1 true ++ m sOut)) := by
  let f : Option Bool → DRoutine kCNF3 (Option Unit) := fun
    | some true => seq (seq (push sNext true) (push sOut true)) (pure none)
    | _ => pure (some ())
  induction bs generalizing m with
  | nil =>
      have hstep : (bind (pop sCur) f).Within m 2 (some ()) m :=
        Within.bind (f := f) (within_pop_nil sCur hcur) (within_pure (some ()) m)
      have hmem : mset (mset (mset m sCur []) sNext (m sNext)) sOut (m sOut) = m := by
        funext ⟨r, hr⟩; match r with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [hcur] <;> first | assumption | symm; assumption
        | _ + 7 => unfold kCNF3 at hr; omega
      simp [readHeaderR, whileTrue, splitUnaryPrefix, f]
      apply within_final hmem
      simpa [readHeaderR, whileTrue, splitUnaryPrefix, f] using Within.loop_done hstep
  | cons b rest ih =>
      cases b with
      | false =>
          have hstep : (bind (pop sCur) f).Within m 2 (some ()) (mset m sCur rest) :=
            Within.bind (f := f) (within_pop_cons sCur hcur) (within_pure (some ()) _)
          have hmem : mset (mset (mset m sCur rest) sNext (m sNext)) sOut (m sOut) =
              mset m sCur rest := by
            funext ⟨r, hr⟩; match r with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp
            | _ + 7 => unfold kCNF3 at hr; omega
          simp [readHeaderR, whileTrue, splitUnaryPrefix, f]
          apply within_final hmem
          simpa [readHeaderR, whileTrue, splitUnaryPrefix, f] using
            (Within.loop_done hstep).mono (show 2 ≤ 4 * (rest.length + 1) + 2 by omega)
      | true =>
          let m1 := mset m sCur rest
          let m2 := mset m1 sNext (true :: m1 sNext)
          let m3 := mset m2 sOut (true :: m2 sOut)
          have hstep : (bind (pop sCur) f).Within m 4 none m3 :=
            Within.bind (f := f) (within_pop_cons sCur hcur)
              (((within_push sNext true m1).seq (within_push sOut true m2)).seq (within_pure none m3))
          have hrec := ih m3 (by simp [m3, m2, m1])
          have hcomb := Within.loop_more hstep hrec
          have hmem : mset (mset (mset m3 sCur (splitUnaryPrefix rest).2) sNext
                (List.replicate (splitUnaryPrefix rest).1 true ++ m3 sNext)) sOut
                (List.replicate (splitUnaryPrefix rest).1 true ++ m3 sOut) =
              mset (mset (mset m sCur (splitUnaryPrefix (true :: rest)).2) sNext
                (List.replicate (splitUnaryPrefix (true :: rest)).1 true ++ m sNext)) sOut
                (List.replicate (splitUnaryPrefix (true :: rest)).1 true ++ m sOut) := by
            funext ⟨r, hr⟩; match r with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [m3, m2, m1, splitUnaryPrefix, rep_append_true] <;> first | assumption | symm; assumption
            | _ + 7 => unfold kCNF3 at hr; omega
          rw [hmem] at hcomb
          exact hcomb.mono (by simp; omega)

def readVarR : DRoutine kCNF3 Unit :=
  whileTrue sCur (push sVar true)

private theorem within_readVarR (bs : Bits) (m : Mem kCNF3) (hcur : m sCur = bs) :
    readVarR.Within m (3 * bs.length + 2) ()
      (mset (mset m sCur (splitUnaryPrefix bs).2) sVar
        (List.replicate (splitUnaryPrefix bs).1 true ++ m sVar)) := by
  let f : Option Bool → DRoutine kCNF3 (Option Unit) := fun
    | some true => seq (push sVar true) (pure none)
    | _ => pure (some ())
  induction bs generalizing m with
  | nil =>
      have hstep : (bind (pop sCur) f).Within m 2 (some ()) m :=
        Within.bind (f := f) (within_pop_nil sCur hcur) (within_pure (some ()) m)
      have hmem : mset (mset m sCur []) sVar (m sVar) = m := by
        funext ⟨r, hr⟩; match r with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [hcur] <;> first | assumption | symm; assumption
        | _ + 7 => unfold kCNF3 at hr; omega
      simp [readVarR, whileTrue, splitUnaryPrefix, f]
      apply within_final hmem
      simpa [readVarR, whileTrue, splitUnaryPrefix, f] using Within.loop_done hstep
  | cons b rest ih =>
      cases b with
      | false =>
          have hstep : (bind (pop sCur) f).Within m 2 (some ()) (mset m sCur rest) :=
            Within.bind (f := f) (within_pop_cons sCur hcur) (within_pure (some ()) _)
          have hmem : mset (mset m sCur rest) sVar (m sVar) = mset m sCur rest := by
            funext ⟨r, hr⟩; match r with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp
            | _ + 7 => unfold kCNF3 at hr; omega
          simp [readVarR, whileTrue, splitUnaryPrefix, f]
          apply within_final hmem
          simpa [readVarR, whileTrue, splitUnaryPrefix, f] using
            (Within.loop_done hstep).mono (show 2 ≤ 3 * (rest.length + 1) + 2 by omega)
      | true =>
          let m1 := mset m sCur rest
          let m2 := mset m1 sVar (true :: m1 sVar)
          have hstep : (bind (pop sCur) f).Within m 3 none m2 :=
            Within.bind (f := f) (within_pop_cons sCur hcur)
              ((within_push sVar true m1).seq (within_pure none m2))
          have hrec := ih m2 (by simp [m2, m1])
          have hcomb := Within.loop_more hstep hrec
          have hmem : mset (mset m2 sCur (splitUnaryPrefix rest).2) sVar
                (List.replicate (splitUnaryPrefix rest).1 true ++ m2 sVar) =
              mset (mset m sCur (splitUnaryPrefix (true :: rest)).2) sVar
                (List.replicate (splitUnaryPrefix (true :: rest)).1 true ++ m sVar) := by
            funext ⟨r, hr⟩; match r with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [m2, m1, splitUnaryPrefix, rep_append_true] <;> first | assumption | symm; assumption
            | _ + 7 => unfold kCNF3 at hr; omega
          rw [hmem] at hcomb
          exact hcomb.mono (by simp; omega)

def emitLitS (vStack : Fin 7) (sign : Bool) : DRoutine kCNF3 Unit :=
  seq (copyAll vStack sOut sTmp)
    (seq (push sOut false)
      (push sOut sign))

private theorem within_emitLitS {vStack : Fin 7} (hvo : vStack ≠ sOut) (hvt : vStack ≠ sTmp)
    (sign : Bool) (v : Nat) (m : Mem kCNF3)
    (hv : m vStack = List.replicate v true) (htmp : m sTmp = []) :
    (emitLitS vStack sign).Within m (7 * v + 6) ()
      (mset m sOut ((rawLit v sign).reverse ++ m sOut)) := by
  have h1 := within_copyAll hvo hvt (by decide) m htmp
  rw [hv, List.length_replicate] at h1
  let m1 := mset m sOut (List.replicate v true ++ m sOut)
  have h2 := within_push sOut false m1
  let m2 := mset m1 sOut (false :: m1 sOut)
  have h3 := within_push sOut sign m2
  have hcomb := h1.seq (h2.seq h3)
  have hmem : mset m2 sOut (sign :: m2 sOut) = mset m sOut ((rawLit v sign).reverse ++ m sOut) := by
    funext ⟨r, hr⟩; match r with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
        simp [m2, m1, rawLit, unary, List.reverse_append, List.reverse_replicate]
    | _ + 7 => unfold kCNF3 at hr; omega
  rw [hmem] at hcomb
  exact hcomb.mono (by omega)

def emitSameTriple (sign : Bool) : DRoutine kCNF3 Unit :=
  seq (push sOut true)
    (seq (emitLitS sNext sign)
      (seq (emitLitS sNext sign)
        (emitLitS sNext sign)))

private theorem within_emitSameTriple (sign : Bool) (cur : Nat) (m : Mem kCNF3)
    (hnext : m sNext = List.replicate cur true) (htmp : m sTmp = []) :
    (emitSameTriple sign).Within m (21 * cur + 19) ()
      (mset m sOut ((rawTriple cur sign cur sign cur sign).reverse ++ m sOut)) := by
  have h0 := within_push sOut true m
  let m0 := mset m sOut (true :: m sOut)
  have h1 := within_emitLitS (vStack := sNext) (by decide) (by decide) sign cur m0
    (by simp [m0, hnext]) (by simp [m0, htmp])
  let m1 := mset m0 sOut ((rawLit cur sign).reverse ++ m0 sOut)
  have h2 := within_emitLitS (vStack := sNext) (by decide) (by decide) sign cur m1
    (by simp [m1, m0, hnext]) (by simp [m1, m0, htmp])
  let m2 := mset m1 sOut ((rawLit cur sign).reverse ++ m1 sOut)
  have h3 := within_emitLitS (vStack := sNext) (by decide) (by decide) sign cur m2
    (by simp [m2, m1, m0, hnext]) (by simp [m2, m1, m0, htmp])
  have hcomb := h0.seq (h1.seq (h2.seq h3))
  have hmem : mset m2 sOut ((rawLit cur sign).reverse ++ m2 sOut) =
      mset m sOut ((rawTriple cur sign cur sign cur sign).reverse ++ m sOut) := by
    funext ⟨r, hr⟩; match r with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
        simp [m2, m1, m0, rawTriple, List.reverse_append, List.append_assoc]
    | _ + 7 => unfold kCNF3 at hr; omega
  rw [hmem] at hcomb
  exact hcomb.mono (by omega)

def pass2ClauseR : DRoutine kCNF3 Unit :=
  loop (bind (pop sCur) fun
    | some true =>
        seq readVarR
          (bind (pop sCur) fun osign =>
            let sign := osign.getD false
            seq (push sOut true)
              (seq (emitLitS sNext false)
                (seq (emitLitS sVar sign)
                  (seq (clearStack sVar)
                    (seq (push sNext true)
                      (seq (emitLitS sNext true)
                        (pure none)))))))
    | _ =>
        seq (emitSameTriple false)
          (seq (push sNext true)
            (pure (some ()))))

private theorem within_pass2ClauseR_aux : ∀ (fuel B cur : Nat) (bs : Bits) (m : Mem kCNF3),
    bs.length ≤ fuel →
    m sCur = bs →
    m sNext = List.replicate cur true →
    m sVar = [] →
    m sTmp = [] →
    cur + bs.length + 1 ≤ B →
    pass2ClauseR.Within m ((bs.length + 1) * (25 * B + 35)) ()
      (mset (mset (mset m sCur (pass2ClauseSpec cur bs).2.2) sNext
        (List.replicate (pass2ClauseSpec cur bs).1 true)) sOut
        ((pass2ClauseSpec cur bs).2.1.reverse ++ m sOut)) := by
  let f : Option Bool → DRoutine kCNF3 (Option Unit) := fun
    | some true =>
        seq readVarR
          (bind (pop sCur) fun osign =>
            let sign := osign.getD false
            seq (push sOut true)
              (seq (emitLitS sNext false)
                (seq (emitLitS sVar sign)
                  (seq (clearStack sVar)
                    (seq (push sNext true)
                      (seq (emitLitS sNext true)
                        (pure none)))))))
    | _ =>
        seq (emitSameTriple false)
          (seq (push sNext true)
            (pure (some ())))
  intro fuel
  induction fuel with
  | zero =>
      intro B cur bs m hlen hcur hnext hvar htmp hB
      cases bs with
      | nil =>
          have hpop := within_pop_nil sCur hcur
          have htr := within_emitSameTriple false cur m hnext htmp
          let m1 := mset m sOut ((rawTriple cur false cur false cur false).reverse ++ m sOut)
          have hinc := within_push sNext true m1
          let m2 := mset m1 sNext (true :: m1 sNext)
          have hstep : (bind (pop sCur) f).Within m (21 * cur + 22) (some ()) m2 := by
            have hb := Within.bind (f := f) hpop (htr.seq (hinc.seq (within_pure (some ()) m2)))
            exact hb.mono (by omega)
          have hmem : m2 = mset (mset (mset m sCur (pass2ClauseSpec cur []).2.2) sNext
              (List.replicate (pass2ClauseSpec cur []).1 true)) sOut
              ((pass2ClauseSpec cur []).2.1.reverse ++ m sOut) := by
            funext ⟨r, hr⟩; match r with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [m2, m1, hnext, hcur, List.replicate_succ] <;> first | assumption | symm; assumption
            | _ + 7 => unfold kCNF3 at hr; omega
          rw [hmem] at hstep
          exact (Within.loop_done hstep).mono (by simp; omega)
      | cons _ _ => simp at hlen
  | succ fuel ih =>
      intro B cur bs m hlen hcur hnext hvar htmp hB
      cases bs with
      | nil =>
          have hpop := within_pop_nil sCur hcur
          have htr := within_emitSameTriple false cur m hnext htmp
          let m1 := mset m sOut ((rawTriple cur false cur false cur false).reverse ++ m sOut)
          have hinc := within_push sNext true m1
          let m2 := mset m1 sNext (true :: m1 sNext)
          have hstep : (bind (pop sCur) f).Within m (21 * cur + 22) (some ()) m2 := by
            have hb := Within.bind (f := f) hpop (htr.seq (hinc.seq (within_pure (some ()) m2)))
            exact hb.mono (by omega)
          have hmem : m2 = mset (mset (mset m sCur (pass2ClauseSpec cur []).2.2) sNext
              (List.replicate (pass2ClauseSpec cur []).1 true)) sOut
              ((pass2ClauseSpec cur []).2.1.reverse ++ m sOut) := by
            funext ⟨r, hr⟩; match r with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [m2, m1, hnext, hcur, List.replicate_succ] <;> first | assumption | symm; assumption
            | _ + 7 => unfold kCNF3 at hr; omega
          rw [hmem] at hstep
          exact (Within.loop_done hstep).mono (by simp; omega)
      | cons b rest =>
          cases b with
          | false =>
              have hpop := within_pop_cons sCur hcur
              let m0 := mset m sCur rest
              have htr := within_emitSameTriple false cur m0 (by simp [m0, hnext]) (by simp [m0, htmp])
              let m1 := mset m0 sOut ((rawTriple cur false cur false cur false).reverse ++ m0 sOut)
              have hinc := within_push sNext true m1
              let m2 := mset m1 sNext (true :: m1 sNext)
              have hstep : (bind (pop sCur) f).Within m (21 * cur + 22) (some ()) m2 := by
                have hb := Within.bind (f := f) hpop (htr.seq (hinc.seq (within_pure (some ()) m2)))
                exact hb.mono (by omega)
              have hmem : m2 = mset (mset (mset m sCur (pass2ClauseSpec cur (false :: rest)).2.2) sNext
                  (List.replicate (pass2ClauseSpec cur (false :: rest)).1 true)) sOut
                  ((pass2ClauseSpec cur (false :: rest)).2.1.reverse ++ m sOut) := by
                funext ⟨r, hr⟩; match r with
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [m2, m1, m0, hnext, List.replicate_succ] <;> first | assumption | symm; assumption
                | _ + 7 => unfold kCNF3 at hr; omega
              rw [hmem] at hstep
              have hmul : 1 * (25 * B + 35) ≤ (rest.length + 1 + 1) * (25 * B + 35) :=
                Nat.mul_le_mul_right _ (by omega)
              have hcurB : cur ≤ B := by simp at hB; omega
              exact (Within.loop_done hstep).mono (by simp only [List.length_cons]; omega)
          | true =>
              have hpop1 := within_pop_cons sCur hcur
              let m1 := mset m sCur rest
              have hrv := within_readVarR rest m1 (by simp [m1])
              let v := (splitUnaryPrefix rest).1
              let r1 := (splitUnaryPrefix rest).2
              have hvle : v ≤ rest.length := splitUnaryPrefix_fst_le rest
              have hr1le : r1.length ≤ rest.length := splitUnaryPrefix_snd_le rest
              let m2 := mset (mset m1 sCur r1) sVar (List.replicate v true ++ m1 sVar)
              have hm2var : m2 sVar = List.replicate v true := by simp [m2, m1, hvar]
              have hm2cur : m2 sCur = r1 := by simp [m2]
              let osign : Option Bool := r1.head?
              let sign : Bool := osign.getD false
              let r2 : Bits := r1.tail
              have hpop2 : (pop sCur).Within m2 1 osign (mset m2 sCur r2) := by
                have := within_pop sCur m2; rwa [hm2cur] at this
              let m3 := mset m2 sCur r2
              have hpout := within_push sOut true m3
              let m4 := mset m3 sOut (true :: m3 sOut)
              have hl1 := within_emitLitS (vStack := sNext) (by decide) (by decide) false cur m4
                (by simp [m4, m3, m2, m1, hnext]) (by simp [m4, m3, m2, m1, htmp])
              let m5 := mset m4 sOut ((rawLit cur false).reverse ++ m4 sOut)
              have hl2 := within_emitLitS (vStack := sVar) (by decide) (by decide) sign v m5
                (by simp [m5, m4, m3, hm2var]) (by simp [m5, m4, m3, m2, m1, htmp])
              let m6 := mset m5 sOut ((rawLit v sign).reverse ++ m5 sOut)
              have hclv := within_clearStack sVar m6
              have hm6var : m6 sVar = List.replicate v true := by simp [m6, m5, m4, m3, hm2var]
              rw [hm6var, List.length_replicate] at hclv
              let m7 := mset m6 sVar []
              have hinc := within_push sNext true m7
              let m8 := mset m7 sNext (true :: m7 sNext)
              have hm8next : m8 sNext = List.replicate (cur + 1) true := by
                simp [m8, m7, m6, m5, m4, m3, m2, m1, hnext, List.replicate_succ]
              have hl3 := within_emitLitS (vStack := sNext) (by decide) (by decide) true (cur + 1) m8
                hm8next (by simp [m8, m7, m6, m5, m4, m3, m2, m1, htmp])
              let m9 := mset m8 sOut ((rawLit (cur + 1) true).reverse ++ m8 sOut)
              let ksign : Option Bool → DRoutine kCNF3 (Option Unit) := fun os =>
                let sg := os.getD false
                seq (push sOut true)
                  (seq (emitLitS sNext false)
                    (seq (emitLitS sVar sg)
                      (seq (clearStack sVar)
                        (seq (push sNext true)
                          (seq (emitLitS sNext true)
                            (pure none))))))
              have hbody_step : (bind (pop sCur) f).Within m
                  (1 + ((3 * rest.length + 2) + (1 + (1 + ((7 * cur + 6) + ((7 * v + 6) +
                    ((3 * v + 2) + (1 + ((7 * (cur + 1) + 6) + 1))))))))) none m9 :=
                Within.bind (f := f) hpop1
                  (hrv.seq (Within.bind (f := ksign) hpop2
                    (hpout.seq (hl1.seq (hl2.seq (hclv.seq (hinc.seq (hl3.seq (within_pure none m9)))))))))
              have hstep : (bind (pop sCur) f).Within m (25 * B + 35) none m9 := by
                refine hbody_step.mono ?_
                simp only [List.length_cons] at hB
                have : rest.length ≤ B := by omega
                have : cur ≤ B := by omega
                have : v ≤ B := by omega
                omega
              have hr2le : r2.length ≤ rest.length := by
                dsimp [r2]
                cases hr1eq : r1 with
                | nil => simp
                | cons _ _ => rw [hr1eq] at hr1le; simp at hr1le ⊢; omega
              simp at hlen
              have hB2 : cur + 1 + r2.length + 1 ≤ B := by simp at hB; omega
              have hrec := ih B (cur + 1) r2 m9 (by omega)
                (by simp [m9, m8, m7, m6, m5, m4, m3])
                (by simp [m9, hm8next])
                (by simp [m9, m8, m7])
                (by simp [m9, m8, m7, m6, m5, m4, m3, m2, m1, htmp])
                hB2
              have hcomb := Within.loop_more hstep hrec
              have hmem : mset (mset (mset m9 sCur (pass2ClauseSpec (cur + 1) r2).2.2) sNext
                    (List.replicate (pass2ClauseSpec (cur + 1) r2).1 true)) sOut
                    ((pass2ClauseSpec (cur + 1) r2).2.1.reverse ++ m9 sOut) =
                  mset (mset (mset m sCur (pass2ClauseSpec cur (true :: rest)).2.2) sNext
                    (List.replicate (pass2ClauseSpec cur (true :: rest)).1 true)) sOut
                    ((pass2ClauseSpec cur (true :: rest)).2.1.reverse ++ m sOut) := by
                rw [pass2ClauseSpec_true]
                funext ⟨r, hr⟩; match r with
                | 6 =>
                  have hm9o : m9 sOut = (rawTriple cur false v sign (cur + 1) true).reverse ++ m sOut := by
                    simp [m9, m8, m7, m6, m5, m4, m3, m2, m1, rawTriple, List.reverse_append, List.append_assoc]
                  simp [hm9o, v, sign, osign, r1, r2, List.reverse_append, List.append_assoc]
                | 0 | 1 | 2 | 3 | 4 | 5 =>
                  simp [m9, m8, m7, m6, m5, m4, m3, m2, m1, hvar, r2, r1]
                | _ + 7 => unfold kCNF3 at hr; omega
              rw [hmem] at hcomb
              refine hcomb.mono ?_
              have hmul : (r2.length + 1) * (25 * B + 35) ≤ (rest.length + 1) * (25 * B + 35) :=
                Nat.mul_le_mul_right _ (by omega)
              have hsuc : (rest.length + 1 + 1) * (25 * B + 35) =
                  (rest.length + 1) * (25 * B + 35) + (25 * B + 35) := Nat.succ_mul ..
              simp only [List.length_cons]
              omega

private theorem within_pass2ClauseR (B cur : Nat) (bs : Bits) (m : Mem kCNF3)
    (hcur : m sCur = bs)
    (hnext : m sNext = List.replicate cur true)
    (hvar : m sVar = [])
    (htmp : m sTmp = [])
    (hB : cur + bs.length + 1 ≤ B) :
    pass2ClauseR.Within m ((bs.length + 1) * (25 * B + 35)) ()
      (mset (mset (mset m sCur (pass2ClauseSpec cur bs).2.2) sNext
        (List.replicate (pass2ClauseSpec cur bs).1 true)) sOut
        ((pass2ClauseSpec cur bs).2.1.reverse ++ m sOut)) :=
  within_pass2ClauseR_aux bs.length B cur bs m (Nat.le_refl _) hcur hnext hvar htmp hB

def pass2R : DRoutine kCNF3 Unit :=
  loop (bind (pop sCur) fun
    | some true =>
        seq (emitSameTriple true)
          (seq pass2ClauseR
            (pure none))
    | _ => pure (some ()))

private theorem within_pass2R_aux : ∀ (fuel B cur : Nat) (bs : Bits) (m : Mem kCNF3),
    bs.length ≤ fuel →
    m sCur = bs →
    m sNext = List.replicate cur true →
    m sVar = [] →
    m sTmp = [] →
    cur + bs.length + 1 ≤ B →
    ∃ m', pass2R.Within m ((bs.length + 1) * ((bs.length + 1) * (25 * B + 35) + (21 * B + 25))) () m' ∧
      m' sOut = (pass2Spec cur bs).reverse ++ m sOut := by
  let f : Option Bool → DRoutine kCNF3 (Option Unit) := fun
    | some true =>
        seq (emitSameTriple true)
          (seq pass2ClauseR
            (pure none))
    | _ => pure (some ())
  intro fuel
  induction fuel with
  | zero =>
      intro B cur bs m hlen hcur _ _ _ _
      cases bs with
      | nil =>
          have hstep : (bind (pop sCur) f).Within m 2 (some ()) m :=
            Within.bind (f := f) (within_pop_nil sCur hcur) (within_pure (some ()) m)
          refine ⟨m, (Within.loop_done hstep).mono (by simp; omega), by simp⟩
      | cons _ _ => simp at hlen
  | succ fuel ih =>
      intro B cur bs m hlen hcur hnext hvar htmp hB
      cases bs with
      | nil =>
          have hstep : (bind (pop sCur) f).Within m 2 (some ()) m :=
            Within.bind (f := f) (within_pop_nil sCur hcur) (within_pure (some ()) m)
          refine ⟨m, (Within.loop_done hstep).mono (by simp; omega), by simp⟩
      | cons b rest =>
          cases b with
          | false =>
              have hstep : (bind (pop sCur) f).Within m 2 (some ()) (mset m sCur rest) :=
                Within.bind (f := f) (within_pop_cons sCur hcur) (within_pure (some ()) _)
              refine ⟨mset m sCur rest, (Within.loop_done hstep).mono ?_, by simp⟩
              have h1 : 1 * (21 * B + 25) ≤ (rest.length + 1 + 1) * ((rest.length + 1 + 1) * (25 * B + 35) + (21 * B + 25)) :=
                Nat.mul_le_mul (by omega) (by omega)
              simp only [List.length_cons]; omega
          | true =>
              have hpop := within_pop_cons sCur hcur
              let m1 := mset m sCur rest
              have htr := within_emitSameTriple true cur m1 (by simp [m1, hnext]) (by simp [m1, htmp])
              let m2 := mset m1 sOut ((rawTriple cur true cur true cur true).reverse ++ m1 sOut)
              have hB1 : cur + rest.length + 1 ≤ B := by simp at hB; omega
              have hcl := within_pass2ClauseR B cur rest m2
                (by simp [m2, m1])
                (by simp [m2, m1, hnext])
                (by simp [m2, m1, hvar])
                (by simp [m2, m1, htmp])
                hB1
              let res := pass2ClauseSpec cur rest
              let m3 := mset (mset (mset m2 sCur res.2.2) sNext (List.replicate res.1 true))
                sOut (res.2.1.reverse ++ m2 sOut)
              have hstep : (bind (pop sCur) f).Within m
                  ((rest.length + 1) * (25 * B + 35) + (21 * B + 25)) none m3 := by
                have hb := Within.bind (f := f) hpop (htr.seq (hcl.seq (within_pure none m3)))
                have hcurB : cur ≤ B := by omega
                exact hb.mono (by omega)
              have hremle : res.2.2.length ≤ rest.length := pass2ClauseSpec_le cur rest
              simp at hlen
              have hB2 : res.1 + res.2.2.length + 1 ≤ B := by
                have hc := pass2ClauseSpec_cur_le cur rest
                dsimp [res] at hc ⊢
                simp at hB; omega
              obtain ⟨m', hrec, hout'⟩ := ih B res.1 res.2.2 m3 (by omega)
                (by simp [m3])
                (by simp [m3])
                (by simp [m3, m2, m1, hvar])
                (by simp [m3, m2, m1, htmp])
                hB2
              have hcomb := Within.loop_more hstep hrec
              refine ⟨m', hcomb.mono ?_, ?_⟩
              · let K := (rest.length + 2) * (25 * B + 35) + (21 * B + 25)
                have hstepK : (rest.length + 1) * (25 * B + 35) + (21 * B + 25) ≤ K := by
                  dsimp [K]
                  have := Nat.mul_le_mul_right (25 * B + 35) (show rest.length + 1 ≤ rest.length + 2 by omega)
                  omega
                have hinner : (res.2.2.length + 1) * (25 * B + 35) + (21 * B + 25) ≤ K := by
                  dsimp [K]
                  have := Nat.mul_le_mul_right (25 * B + 35) (show res.2.2.length + 1 ≤ rest.length + 2 by omega)
                  omega
                have hrecK : (res.2.2.length + 1) * ((res.2.2.length + 1) * (25 * B + 35) + (21 * B + 25)) ≤
                    (rest.length + 1) * K :=
                  Nat.mul_le_mul (by omega) hinner
                have hsuc : (rest.length + 2) * K = (rest.length + 1) * K + K := Nat.succ_mul ..
                simp only [List.length_cons]
                change _ ≤ (rest.length + 2) * K
                omega
              · rw [pass2Spec_true]
                have hm3o : m3 sOut = res.2.1.reverse ++ (rawTriple cur true cur true cur true).reverse ++ m sOut := by
                  simp [m3, m2, m1, List.append_assoc]
                rw [hout', hm3o]
                simp [res, List.reverse_append, List.append_assoc]

private theorem within_pass2R (B cur : Nat) (bs : Bits) (m : Mem kCNF3)
    (hcur : m sCur = bs)
    (hnext : m sNext = List.replicate cur true)
    (hvar : m sVar = [])
    (htmp : m sTmp = [])
    (hB : cur + bs.length + 1 ≤ B) :
    ∃ m', pass2R.Within m ((bs.length + 1) * ((bs.length + 1) * (25 * B + 35) + (21 * B + 25))) () m' ∧
      m' sOut = (pass2Spec cur bs).reverse ++ m sOut :=
  within_pass2R_aux bs.length B cur bs m (Nat.le_refl _) hcur hnext hvar htmp hB

def cnf3Routine : DRoutine kCNF3 Unit :=
  seq (moveAll sIn sCur)
    (seq readHeaderR
      (seq pass1R
        (seq (push sOut false)
          (seq (clearStack sCur)
            (seq (moveAll sSave sCur)
              (seq pass2R
                (push sOut false)))))))

def cnf3RoutinePoly : Polynomial :=
  let n := Polynomial.input
  let n1 := Polynomial.add n (.constant 1)
  let B := Polynomial.add n (.constant 2)
  let p2 := Polynomial.mul n1
    (.add (.mul n1 (.add (.mul (.constant 25) B) (.constant 35)))
          (.add (.mul (.constant 21) B) (.constant 25)))
  .add (.mul (.constant 40) n) (.add (.constant 20) p2)

private theorem splitUnaryPrefix_sum_le (x : Bits) :
    (splitUnaryPrefix x).1 + (splitUnaryPrefix x).2.length ≤ x.length := by
  induction x with
  | nil => simp [splitUnaryPrefix]
  | cons b tl ih =>
      cases b with
      | false => simp [splitUnaryPrefix]
      | true => simp [splitUnaryPrefix]; omega

theorem within_cnf3Routine (x : Bits) :
    ∃ m, cnf3Routine.Within (initMem sIn x) (cnf3RoutinePoly.eval x.length) () m ∧
      (m sOut).reverse = cnf3Bits x := by
  let m0 := initMem sIn x
  have hm1 := within_moveAll (src := sIn) (dst := sCur) (by decide) m0
  have hm0in : m0 sIn = x.reverse := by simp [m0]
  rw [hm0in, List.reverse_reverse] at hm1
  let m1 := mset (mset m0 sIn []) sCur (x ++ m0 sCur)
  have hm1cur : m1 sCur = x := by simp [m1, m0]
  have hhdr := within_readHeaderR x m1 hm1cur
  let n := (splitUnaryPrefix x).1
  let rest := (splitUnaryPrefix x).2
  have hsum_split : n + rest.length ≤ x.length := splitUnaryPrefix_sum_le x
  let m2 := mset (mset (mset m1 sCur rest) sNext (List.replicate n true ++ m1 sNext))
    sOut (List.replicate n true ++ m1 sOut)
  have hp1 := within_pass1R rest m2 (by simp [m2])
  let p1 := pass1Spec rest
  have hp1c : p1.2.1.length ≤ rest.length := pass1Spec_consumed_le rest
  let m3 := mset (mset (mset m2 sCur p1.2.2) sSave (p1.2.1.reverse ++ m2 sSave))
    sOut (List.replicate p1.1 true ++ m2 sOut)
  have hpush1 := within_push sOut false m3
  let m4 := mset m3 sOut (false :: m3 sOut)
  have hcl := within_clearStack sCur m4
  have hm4cur : m4 sCur = p1.2.2 := by simp [m4, m3]
  rw [hm4cur] at hcl
  have hp1rem : p1.2.2.length ≤ rest.length := by
    have h := congrArg List.length (pass1Spec_sum rest)
    dsimp [p1]; simp at h; omega
  let m5 := mset m4 sCur []
  have hmov := within_moveAll (src := sSave) (dst := sCur) (by decide) m5
  have hm5save : m5 sSave = p1.2.1.reverse := by simp [m5, m4, m3, m2, m1, m0]
  rw [hm5save, List.reverse_reverse] at hmov
  let m6 := mset (mset m5 sSave []) sCur (p1.2.1 ++ m5 sCur)
  have hB : n + p1.2.1.length + 1 ≤ x.length + 2 := by omega
  obtain ⟨m7, hp2, hm7out⟩ := within_pass2R (x.length + 2) n p1.2.1 m6
    (by simp [m6, m5])
    (by simp [m6, m5, m4, m3, m2, m1, m0])
    (by simp [m6, m5, m4, m3, m2, m1, m0])
    (by simp [m6, m5, m4, m3, m2, m1, m0])
    hB
  have hpush2 := within_push sOut false m7
  let m8 := mset m7 sOut (false :: m7 sOut)
  have hcomb := hm1.seq (hhdr.seq (hp1.seq (hpush1.seq (hcl.seq (hmov.seq (hp2.seq hpush2))))))
  refine ⟨m8, hcomb.mono ?_, ?_⟩
  · simp only [cnf3RoutinePoly, Polynomial.eval, List.length_reverse]
    have hp2le : (p1.2.1.length + 1) * ((p1.2.1.length + 1) * (25 * (x.length + 2) + 35) +
        (21 * (x.length + 2) + 25)) ≤
      (x.length + 1) * ((x.length + 1) * (25 * (x.length + 2) + 35) +
        (21 * (x.length + 2) + 25)) :=
      Nat.mul_le_mul (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
    dsimp [p1] at hp1c hp1rem hp2le ⊢
    omega
  · have hm6out : m6 sOut = false :: List.replicate (n + p1.1) true := by
      have hm2o : m2 sOut = List.replicate n true := by simp [m2, m1, m0]
      have hm3o : m3 sOut = List.replicate (n + p1.1) true := by
        simp [m3, hm2o, rep_add, Nat.add_comm]
      simp [m6, m5, m4, hm3o]
    have hm8out : m8 sOut = false :: (pass2Spec n p1.2.1).reverse ++ (false :: List.replicate (n + p1.1) true) := by
      simp [m8, hm7out, hm6out]
    rw [hm8out]
    simp [cnf3Bits, n, rest, p1, unary, List.reverse_append, List.reverse_replicate, List.append_assoc]

end CNF3Stage

/-- Stage 3 universal polynomial one-tape `Transduction` converting any encoded
`NumberedCNF` into an encoded `NumberedFormula`. -/
def cnfTo3CNFTransduction : Transduction CNF3Stage.cnf3Bits :=
  CNF3Stage.cnf3Routine.toTransduction CNF3Stage.sIn CNF3Stage.sOut
    CNF3Stage.cnf3Bits
    CNF3Stage.cnf3RoutinePoly
    CNF3Stage.within_cnf3Routine

end DiceReduction.Cook.Bit
