import DiceReduction.VerifierTime

namespace DiceReduction.Verifier
open Encoding

/-- Count transitions actually executed. In particular an early reject charges
only transitions through that reject, not the residual fuel. -/
def measured (step : Transition σ α) : Nat → σ → Option α × Nat
  | 0, _ => (none,0)
  | n+1, s =>
    match step s with
    | .inl a => (some a,1)
    | .inr t => let r := measured step n t; (r.1,r.2+1)

theorem measured_spec (step : Transition σ α) (n : Nat) (s : σ) :
    (measured step n s).1 = run step n s ∧ (measured step n s).2 ≤ n := by
  induction n generalizing s with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ n ih =>
    cases h : step s with
    | inl a => simp [measured,run,h]
    | inr t => have := ih t; simp_all [measured,run]

theorem run_mono {step : Transition σ α} (h : run step n s = some a)
    (le : n ≤ m) : run step m s = some a := by
  induction n generalizing m s with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases ht : step s with
      | inl b => simpa [run,ht] using h
      | inr t =>
        exact (show run step m t = some a from ih (by simpa [run,ht] using h) (by omega)) |>
          (by simpa [run,ht] using ·)

abbrev Stage (α : Type) := Option α × Nat

/-- Joining stages costs one dispatch and immediately stops on failure. -/
def thenStage (first : Stage α) (next : α → Stage β) : Stage β :=
  match first with
  | (none,k) => (none,k+1)
  | (some a,k) => let r := next a; (r.1,k+r.2+1)

theorem then_value (s : Stage α) (f : α → Stage β) :
    (thenStage s f).1 = s.1.bind (fun a => (f a).1) := by
  rcases s with ⟨_ | a,k⟩ <;> rfl

theorem then_bound (s : Stage α) (f : α → Stage β)
    (hs : s.2 ≤ n) (hf : ∀ a, (f a).2 ≤ m) : (thenStage s f).2 ≤ n+m+1 := by
  rcases s with ⟨_ | a,k⟩
  · simp [thenStage] at *; omega
  · have := hf a; simp [thenStage] at *; omega

def flattenStage (s : Stage (Option α)) : Stage α := (s.1.join,s.2+1)

def parseAt (n : Nat) (bits : Bits) : Stage (List Nat) :=
  flattenStage (measured fieldStep (parseFuel n) (.reverse bits []))

def parseStage (bits : Bits) := parseAt bits.length bits

def tripleStage (n : Nat) (ns : List Nat) : Stage (List Visit) :=
  flattenStage (measured tripleStep (parseFuel n) (.scan ns []))

def checkStage (n : Nat) (ns : List Nat) (vs : List Visit) : Stage Bool :=
  measured checkStep (checkFuel n) (.init ns vs)

/-- An encoded input and certificate arrive as two linked bit lists. Count one
scan to obtain their lengths, four stage transitions, and all individual
parser, decoder, and checker steps. Input lengths are reused as registers. -/
def pipelineAt (nx nw : Nat) (x w : Bits) : Stage Bool :=
  thenStage (parseAt nx x) fun board =>
    thenStage (parseAt nw w) fun numbers =>
      thenStage (tripleStage nw numbers) fun vs =>
        checkStage (nx+nw) board vs

def pipeline (x w : Bits) := pipelineAt x.length w.length x w

/-- Count the two input lengths without a pre-supplied length oracle. A scan
charges one transition per cons cell and a final transition at the end. -/
def lengthScan (bs : Bits) (acc : Nat) : Nat × Nat :=
  match bs with
  | [] => (acc,acc+1)
  | _::t => lengthScan t (acc+1)

theorem lengthScan_spec (bs : Bits) (acc : Nat) :
    lengthScan bs acc = (acc+bs.length,acc+bs.length+1) := by
  induction bs generalizing acc with
  | nil => simp [lengthScan]
  | cons b bs ih => simp [lengthScan,ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

def profile (x w : Bits) : Bool × Nat :=
  let lx := lengthScan x 0
  let lw := lengthScan w 0
  let result := pipelineAt lx.1 lw.1 x w
  (result.1 == some true, result.2+lx.2+lw.2+4)

theorem profile_eq (x w : Bits) : profile x w =
    ((pipeline x w).1 == some true, (pipeline x w).2+x.length+w.length+6) := by
  simp only [profile,lengthScan_spec,Nat.zero_add,pipeline,Prod.mk.injEq,true_and]
  omega

def verifyBits (x w : Bits) : Bool := (profile x w).1

theorem parseStage_value (bs : Bits) : (parseStage bs).1 = fields bs := by
  simp only [parseStage,parseAt,flattenStage,(measured_spec ..).1]
  change (parse bs).join = _
  rw [parse_eq]
  rfl

private theorem pipeline_value (x w : Bits) : (pipeline x w).1 =
    (fields x).bind (fun board => (fields w).bind (fun numbers =>
      ((run tripleStep (parseFuel w.length) (.scan numbers [])).join).bind (fun vs =>
        run checkStep (checkFuel (x.length+w.length)) (.init board vs)))) := by
  change (thenStage (parseStage x) (fun board => thenStage (parseStage w) (fun ns =>
    thenStage (tripleStage w.length ns) (checkStage (x.length+w.length) board)))).1 = _
  simp only [then_value,parseStage_value,tripleStage,checkStage,flattenStage,
    (measured_spec ..).1]

/-- Actual transition bound, including malformed strings and rejected certificates. -/
theorem profile_time (x w : Bits) :
    (profile x w).2 ≤ checkFuel (x.length+w.length) + 5*(x.length+w.length) + 18 := by
  have pf (bs : Bits) : (parseStage bs).2 ≤ parseFuel bs.length+1 :=
    Nat.add_le_add_right (measured_spec ..).2 1
  have pt (ns : List Nat) : (tripleStage w.length ns).2 ≤ parseFuel w.length+1 :=
    Nat.add_le_add_right (measured_spec ..).2 1
  have pc (board : List Nat) (vs : List Visit) : (checkStage (x.length+w.length) board vs).2 ≤
      checkFuel (x.length+w.length) := (measured_spec ..).2
  have hp := then_bound _ _ (pf x) (fun board => then_bound _ _ (pf w) (fun ns =>
    then_bound _ _ (pt ns) (pc board)))
  rw [profile_eq]
  change (pipeline x w).2 ≤ _ at hp
  unfold parseFuel at hp
  omega

theorem verifyBits_sound {x w : Bits} (h : verifyBits x w = true) : language x := by
  unfold verifyBits at h
  rw [profile_eq] at h
  change ((pipeline x w).1 == some true) = true at h
  rw [beq_iff_eq,pipeline_value] at h
  cases hx : fields x with
  | none => simp [hx] at h
  | some ns =>
    cases hw : fields w with
    | none => simp [hx,hw] at h
    | some ws =>
      rw [hx,hw] at h
      change ((run tripleStep (parseFuel w.length) (.scan ws [])).join.bind _) = _ at h
      cases ht : (run tripleStep (parseFuel w.length) (.scan ws [])).join with
      | none => rw [ht] at h; contradiction
      | some vs =>
        rw [ht] at h
        change run checkStep _ (.init ns vs) = some true at h
        have ok := accepted_meaning h
        cases ns with
        | nil => contradiction
        | cons hgt ns => cases ns with
          | nil => contradiction
          | cons wid ds =>
            simp only [meaning,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
              List.all_eq_true,goodDigit] at ok
            obtain ⟨⟨⟨⟨posH,posW⟩,size⟩,labels⟩,route⟩ := ok
            let b : Board := ⟨wid,hgt,ds,posW,posH,size,labels⟩
            have canon : x = input b := by
              rw [fields_canonical hx]
              simp [input,b,numbers,List.append_assoc]
            exact ⟨b,canon ▸ readBoard_input b,vs,(core_correct b vs).mp route⟩

theorem verifyBits_complete {x : Bits} {b : Board} {vs : List Visit}
    (hb : readBoard x = some b) (r : Route b vs) : verifyBits x (certificate vs) = true := by
  rw [readBoard_sound hb]
  unfold verifyBits
  rw [profile_eq]
  change ((pipeline (input b) (certificate vs)).1 == some true) = true
  have enc : input b = numbers (b.height::b.width::b.digits) := by
    simp [input,numbers,List.append_assoc]
  have cf : fields (certificate vs) = some (visitFields vs) := by
    rw [←visit_encoding,fields_numbers]
  have enough := fields_length cf
  have parsed := run_mono (decode_visits_complete vs) (m:=parseFuel (certificate vs).length)
    (by unfold parseFuel; omega)
  have valid := check_complete r (n:=(input b).length+(certificate vs).length) (by omega)
  have bf : fields (input b) = some (b.height::b.width::b.digits) := enc ▸ fields_numbers _
  rw [pipeline_value,bf,cf]
  change ((run tripleStep (parseFuel (certificate vs).length) (.scan (visitFields vs) [])).join.bind _ == some true) = true
  change run tripleStep (parseFuel (certificate vs).length) (.scan (visitFields vs) []) = some (some vs) at parsed
  rw [parsed]
  change (run checkStep _ _ == some true) = true
  rw [valid]
  rfl

/-- Polynomial-size witness and soundness/completeness of the explicitly
clocked verifier for the language of binary instance strings. -/
theorem language_iff (x : Bits) : language x ↔ ∃ w : Bits,
    w.length ≤ x.length*(x.length+26) ∧ verifyBits x w = true := by
  constructor
  · rintro ⟨b,hb,vs,r⟩
    refine ⟨certificate vs,?_,verifyBits_complete hb r⟩
    rw [readBoard_sound hb]
    exact Nat.le_trans (certificate_bound r)
      (Nat.mul_le_mul (input_bounds b).1 (Nat.add_le_add_right (input_bounds b).2 26))
  · rintro ⟨_,_,yes⟩
    exact verifyBits_sound yes

end DiceReduction.Verifier
