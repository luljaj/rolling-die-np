import DiceReduction.PlaneBitCompilerCapStep

namespace DiceReduction.Plane.BitCompiler.SweepMachine
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Words BoardBit Strip

/-- A bounded sequence of nonterminal iterations. -/
inductive Walk (body : DRoutine k (Option A)) : Mem k → Nat → Mem k → Prop
  | nil (m) : Walk body m 0 m
  | cons {m n u t v z} (step : body.Within m t none n) (rest : Walk body n u v) (bound : t+u ≤ z) : Walk body m z v

private theorem Walk.append {body : DRoutine k (Option A)} (a : Walk body m t n) (b : Walk body n u v) :
    Walk body m (t+u) v := by
  induction a with
  | nil => simpa using b
  | cons step _ bound ih => exact .cons step (ih b) (by omega)

private theorem Walk.finish {body : DRoutine k (Option A)} (a : Walk body m t n) (b : (loop body).Within n u out v) :
    (loop body).Within m (t+u) out v := by
  induction a with
  | nil => simpa using b
  | cons step _ bound ih => exact (Within.loop_more step (ih b)).mono (by omega)

private theorem split_sound {q : Key} {xs a b} (h : splitAtMate q xs = some (a,b)) :
    xs = a ++ q::b := by
  induction xs generalizing a b with
  | nil => simp [splitAtMate] at h
  | cons p xs ih =>
    by_cases hp : p=q
    · simp [splitAtMate,hp] at h; obtain ⟨rfl,rfl⟩ := h; simp [hp]
    · cases hm : splitAtMate q xs with
      | none => simp [splitAtMate,hp,hm] at h
      | some v =>
        obtain ⟨l,r⟩ := v
        simp [splitAtMate,hp,hm] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [ih hm]

def capWord (positions : List Nat) := encodeEventList (positions.map Event.death)

private theorem capWord_join (a b : List Nat) (i : Nat) :
    capWord (a++i::b) = capWord a ++ (true::encodeEvent (.death i)) ++ capWord b := by
  simp [capWord,List.append_assoc]

def capSpec (table : List (Nat × Nat)) (xs : List Key) (tail : Bits) (i : Nat) (out : Bits)
    (budget : Nat) : Option (List Nat) → Prop
  | none => ∃ last, capMachine.Within (view (capRegs table (marked xs ++ tail) i out).store) budget false last ∧
      last (reg work4) = []
  | some cs => Walk capStep (view (capRegs table (marked xs ++ tail) i out).store) budget
      (view (capRegs table tail i ((capWord cs).reverse ++ out)).store)

private theorem cap_empty (table : List (Nat × Nat)) (tail out : Bits) (i N : Nat) :
    capSpec table [] tail i out (0*capStepCost N) (some []) := by
  simpa [capSpec,marked,capWord,encodeEventList] using Walk.nil (body := capStep) (view (capRegs table tail i out).store)

theorem segment_run (table : List (Nat × Nat)) (N : Nat) (ht : (encodeList encodePair table).length ≤ N)
    (fuel : Nat) (xs : List Key) (tail out : Bits) (i : Nat) (enough : xs.length ≤ fuel)
    (stop : tail.head? ≠ some true) (bytes : (marked xs).length ≤ N) (levels : i+xs.length ≤ N) :
    capSpec table xs tail i out (xs.length*capStepCost N) (capPositions (tableMate table) fuel i xs) := by
  induction fuel generalizing xs tail out i with
  | zero =>
    cases xs with
    | nil => exact cap_empty table tail out i N
    | cons _ _ => simp at enough
  | succ f ih =>
    cases xs with
    | nil => exact cap_empty table tail out i N
    | cons a xs =>
      have first := open_run table a xs tail out i N stop ht bytes
      cases split : splitAtMate (tableMate table a) xs with
      | none =>
        rw [split] at first
        obtain ⟨v,run,hv⟩ := first
        simp only [capPositions,split,Option.bind_none,capSpec]
        exact ⟨v,(Within.loop_done run).mono (Nat.le_mul_of_pos_left _ (by simp)),hv⟩
      | some pair =>
        obtain ⟨l,r⟩ := pair
        rw [split] at first
        have source := split_sound split
        have size : (a::xs).length = (l.length+r.length)+2 := by rw [source]; simp; omega
        have limits : (marked l).length ≤ N ∧ (marked r).length ≤ N := by
          rw [source] at bytes
          simp only [marked,List.flatMap_cons,List.flatMap_append,List.length_append,List.length_cons] at bytes ⊢
          omega
        let middle := false :: (marked r ++ tail)
        have inner := ih l middle out (i+1) (by omega) (by simp [middle]) limits.1 (by omega)
        have bOpen : Walk capStep (view (capRegs table (marked (a::xs) ++ tail) i out).store) (capStepCost N)
            (view (capRegs table (marked l ++ middle) (i+1) out).store) := .cons first (.nil _) (by omega)
        have time : (a::xs).length*capStepCost N = l.length*capStepCost N + r.length*capStepCost N + 2*capStepCost N := by
          rw [size,Nat.add_mul,Nat.add_mul]
        have cb : 7*i+14 ≤ capStepCost N := by unfold capStepCost; omega
        simp only [capPositions,split,Option.bind_some]
        cases hl : capPositions (tableMate table) f (i+1) l with
        | none =>
          rw [hl] at inner
          obtain ⟨v,run,hv⟩ := inner
          simp [hl,capSpec]
          simp only [List.length_cons] at time
          exact ⟨v,(bOpen.finish run).mono (by omega),hv⟩
        | some left =>
          rw [hl] at inner
          let after := (capWord left).reverse ++ out
          let emitted := (true :: encodeEvent (.death i)).reverse ++ after
          let rest := marked r ++ tail
          have closed := close_run table rest after i
          have bClose : Walk capStep (view (capRegs table middle (i+1) after).store) (capStepCost N)
              (view (capRegs table rest i emitted).store) := .cons closed (.nil _) (by omega)
          have now := (bOpen.append inner).append bClose
          have outer := ih r tail emitted i (by omega) stop limits.2 (by omega)
          cases hr : capPositions (tableMate table) f i r with
          | none =>
            rw [hr] at outer
            obtain ⟨v,run,hv⟩ := outer
            simp [hl,hr,capSpec]
            simp only [List.length_cons] at time
            exact ⟨v,(now.finish run).mono (by omega),hv⟩
          | some right =>
            rw [hr] at outer
            have all := now.append outer
            have clockEq : capStepCost N + l.length*capStepCost N + capStepCost N + r.length*capStepCost N =
                (a::xs).length*capStepCost N := by omega
            rw [clockEq] at all
            simpa [hl,hr,capSpec,capWord_join,after,emitted,List.append_assoc] using all

theorem caps_run (table : List (Nat × Nat)) (xs : List Key) (out : Bits) (N : Nat)
    (ht : (encodeList encodePair table).length ≤ N) (hx : (marked xs).length ≤ N) :
    let start := capRegs table (marked xs) 0 out
    let budget := xs.length*capStepCost N+2
    match capPositions (tableMate table) xs.length 0 xs with
    | none => ∃ final, capMachine.Within (view start.store) budget false final ∧ final (reg work4) = []
    | some p => capMachine.Within (view start.store) budget true
        (view (capRegs table [] 0 ((capWord p).reverse ++ out)).store) := by
  have wc := segment_run table N ht xs.length xs [] out 0 (Nat.le_refl _) (by decide) hx
    (by rw [marked_len] at hx; omega)
  cases hh : capPositions (tableMate table) xs.length 0 xs with
  | none =>
    rw [hh] at wc
    obtain ⟨v,h,hv⟩ := wc
    exact ⟨v,by simpa using h.mono (show xs.length*capStepCost N ≤ xs.length*capStepCost N+2 by omega),hv⟩
  | some p =>
    rw [hh] at wc
    simpa using Walk.finish wc (end_run table _ 0)

end DiceReduction.Plane.BitCompiler.SweepMachine
