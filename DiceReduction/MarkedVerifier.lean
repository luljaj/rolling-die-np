import DiceReduction.MarkedVerifierDigits

namespace DiceReduction.Verifier
open Encoding

def starts (fixed : Bool) (vs : List Visit) : Bool :=
  if fixed then decide (vs.head? = some originVisit) else true

def markedLanguage (p : InitialFaces) (fixed : Bool) (x : Bits) : Prop :=
  ∃ b, readBoard x = some b ∧ ∃ vs, starts fixed vs = true ∧ MarkedRoute p b vs

theorem fixed_language (p : InitialFaces) (x : Bits) : markedLanguage p true x ↔
    ∃ b, readBoard x = some b ∧ ∃ tail, MarkedRoute p b (originVisit::tail) := by
  constructor
  · rintro ⟨b,hb,vs,h,route⟩
    cases vs with
    | nil => simp [starts] at h
    | cons v t => simp [starts] at h; exact ⟨b,hb,t,h ▸ route⟩
  · rintro ⟨b,hb,tail,route⟩
    exact ⟨b,hb,_,by simp [starts],route⟩

theorem free_language (p : InitialFaces) (x : Bits) : markedLanguage p false x ↔
    ∃ b, readBoard x = some b ∧ ∃ vs, MarkedRoute p b vs := by
  simp [markedLanguage,starts]

def startStage (fixed : Bool) (vs : List Visit) : Stage (List Visit) :=
  (if starts fixed vs then some vs else none,1)

def markedPipeline (p : InitialFaces) (fixed : Bool) (nx nw : Nat) (x w : Bits) : Stage Bool :=
  thenStage (parseAt nx x) fun original =>
    thenStage (measured (relabelStep p) (parseFuel nx) (.init original)) fun board =>
      thenStage (parseAt nw w) fun ns =>
        thenStage (tripleStage nw ns) fun vs =>
          thenStage (startStage fixed vs) fun route =>
            checkStage (nx+nw) board route

def markedProfile (p : InitialFaces) (fixed : Bool) (x w : Bits) : Bool × Nat :=
  let lx := lengthScan x 0
  let lw := lengthScan w 0
  let r := markedPipeline p fixed lx.1 lw.1 x w
  (r.1 == some true,r.2+lx.2+lw.2+4)

private theorem marked_value (p : InitialFaces) (fixed : Bool) (x w : Bits) :
    (markedProfile p fixed x w).1 = true ↔ ∃ orig cs vs,
      fields x = some orig ∧ fields w = some cs ∧
      run tripleStep (parseFuel w.length) (.scan cs []) = some (some vs) ∧
      starts fixed vs = true ∧
      run checkStep (checkFuel (x.length+w.length)) (.init (rawUnmark p orig) vs) = some true := by
  simp only [markedProfile,lengthScan_spec,Nat.zero_add,beq_iff_eq,markedPipeline,then_value,
    show ∀ b : Bits, (parseAt b.length b).1=fields b from parseStage_value,
    (measured_spec ..).1,tripleStage,flattenStage,startStage,checkStage]
  cases hx : fields x with
  | none => simp
  | some orig =>
    simp only [Option.some_bind]
    rw [relabel_complete p orig (fields_length hx)]
    simp only [Option.some_bind]
    cases hw : fields w with
    | none => simp
    | some cs =>
      cases ht : run tripleStep (parseFuel w.length) (.scan cs []) with
      | none => simp [ht]
      | some decoded => cases decoded with
        | none => simp [ht]
        | some vs => cases hs : starts fixed vs <;> simp [ht,hs]

theorem marked_time (p : InitialFaces) (fixed : Bool) (x w : Bits) :
    (markedProfile p fixed x w).2 ≤ checkFuel (x.length+w.length)+5*(x.length+w.length)+24 := by
  have pf (bs : Bits) : (parseAt bs.length bs).2 ≤ parseFuel bs.length+1 :=
    Nat.add_le_add_right (measured_spec ..).2 1
  have rel (ns : List Nat) : (measured (relabelStep p) (parseFuel x.length) (.init ns)).2
      ≤ parseFuel x.length := (measured_spec ..).2
  have pt (ns : List Nat) : (tripleStage w.length ns).2 ≤ parseFuel w.length+1 :=
    Nat.add_le_add_right (measured_spec ..).2 1
  have pc (board : List Nat) (vs : List Visit) : (checkStage (x.length+w.length) board vs).2 ≤
      checkFuel (x.length+w.length) := (measured_spec ..).2
  have bound := then_bound _ _ (pf x) (fun orig => then_bound _ _ (rel orig) (fun board =>
    then_bound _ _ (pf w) (fun ns => then_bound _ _ (pt ns) (fun vs =>
    then_bound _ _ (show (startStage fixed vs).2 ≤ 1 from Nat.le_refl _) (pc board)))))
  change (markedPipeline p fixed x.length w.length x w).2 ≤ _ at bound
  unfold parseFuel at bound
  simp only [markedProfile,lengthScan_spec,Nat.zero_add]
  omega

private theorem checked_marked {p : InitialFaces} (s : p.standard) {x : Bits}
    (encoded : fields x = some ns) (hv : starts fixed vs = true)
    (accepted : run checkStep n (.init (rawUnmark p ns) vs) = some true) :
    markedLanguage p fixed x := by
  have ok := accepted_meaning accepted
  cases ns with
  | nil => contradiction
  | cons h ns => cases ns with
    | nil => contradiction
    | cons w ds =>
      simp only [rawUnmark,meaning,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
        List.all_eq_true,goodDigit,List.length_map] at ok
      obtain ⟨⟨⟨⟨posH,posW⟩,size⟩,labels⟩,route⟩ := ok
      have valid (d : Nat) (mem : d ∈ ds) : 1 ≤ d ∧ d ≤ 6 :=
        unmark_input_valid s (labels _ (List.mem_map.mpr ⟨d,mem,rfl⟩))
      let b : Board := ⟨w,h,ds,posW,posH,size,valid⟩
      have enc : x = input b := by rw [fields_canonical encoded]; simp [input,b,numbers,List.append_assoc]
      have sol := (core_correct (canonicalBoard p s b) vs).mp route
      have marked := (marked_route_iff p s (canonicalBoard p s b) vs).mpr sol
      rw [print_canonical] at marked
      exact ⟨b,enc ▸ readBoard_input b,vs,hv,marked⟩

theorem marked_sound {p : InitialFaces} (s : p.standard) {fixed : Bool} {x w : Bits}
    (yes : (markedProfile p fixed x w).1 = true) : markedLanguage p fixed x := by
  obtain ⟨_,_,_,hx,_,_,hs,hr⟩ := (marked_value ..).mp yes
  exact checked_marked s hx hs hr

theorem marked_complete {p : InitialFaces} (s : p.standard) {b : Board} {x : Bits}
    (hb : readBoard x = some b) (hv : starts fixed vs = true) (r : MarkedRoute p b vs) :
    (markedProfile p fixed x (certificate vs)).1 = true := by
  have route : Route (canonicalBoard p s b) vs := (marked_route_iff p s (canonicalBoard p s b) vs).mp (by
    simpa [print_canonical] using r)
  have enc : input b = numbers (b.height::b.width::b.digits) := by simp [input,numbers,List.append_assoc]
  have fx : fields x = some (b.height::b.width::b.digits) := by rw [readBoard_sound hb,enc,fields_numbers]
  have fw : fields (certificate vs) = some (visitFields vs) := by rw [←visit_encoding,fields_numbers]
  have le := fields_length fw
  have de := run_mono (decode_visits_complete vs) (m:=parseFuel (certificate vs).length)
    (by unfold parseFuel; omega)
  apply (marked_value ..).mpr
  refine ⟨_,_,_,fx,fw,de,hv,?_⟩
  apply check_complete_digits route
  change (b.digits.map _).length ≤ _
  rw [List.length_map,readBoard_sound hb]
  have := (input_bounds b).1
  omega

/-- A polynomial-size witness for every prescribed standard die marking,
with the option of forcing the top-left start in that exact pose. -/
theorem marked_language_iff (p : InitialFaces) (s : p.standard) (fixed : Bool) (x : Bits) :
    markedLanguage p fixed x ↔ ∃ w : Bits, w.length ≤ x.length*(x.length+26) ∧
      (markedProfile p fixed x w).1 = true := by
  constructor
  · rintro ⟨b,hb,vs,hv,r⟩
    refine ⟨certificate vs,?_,marked_complete s hb hv r⟩
    have route : Route (canonicalBoard p s b) vs := (marked_route_iff p s (canonicalBoard p s b) vs).mp (by
      simpa [print_canonical] using r)
    have bound := certificate_bound route
    simp only [canonicalBoard,List.length_map] at bound
    rw [readBoard_sound hb]
    exact Nat.le_trans bound (Nat.mul_le_mul (input_bounds b).1 (Nat.add_le_add_right (input_bounds b).2 26))
  · rintro ⟨_,_,yes⟩
    exact marked_sound s yes

end DiceReduction.Verifier
