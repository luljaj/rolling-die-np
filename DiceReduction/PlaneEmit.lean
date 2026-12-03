import DiceReduction.PlaneSweep

namespace DiceReduction.Plane
open Strip

theorem widths_append (a : Nat) (xs ys : List Event) :
    widths a (xs++ys) = (widths a xs).bind (fun b => widths b ys) := by
  induction xs generalizing a with
  | nil => rfl
  | cons e xs ih => by_cases h : usable a e <;> simp [widths,h,ih]

private theorem lift_width {a b} (pre tail : Nat) (w : List Event)
    (h : widths a w = some b) :
    widths (pre+a+tail) (w.map (liftEvent pre)) = some (pre+b+tail) := by
  induction w generalizing a with
  | nil => simp [widths] at h; subst a; rfl
  | cons e w ih =>
    have ok : usable a e = true := by cases hh : usable a e <;> simp_all [widths]
    have remain := ih (a := after a e) (by simpa [widths,ok] using h)
    have safe : usable (pre+a+tail) (liftEvent pre e) = true := by
      cases e <;> simp [usable,liftEvent] at * <;> omega
    have size : after (pre+a+tail) (liftEvent pre e) = pre+(after a e)+tail := by
      cases e <;> simp [usable,liftEvent,after] at * <;> omega
    simpa [widths,safe,size] using remain

theorem rotate_width (kind : BoxKind) (k : Nat) :
    widths 0 (rotateBox k kind) = some (arity kind) := by
  induction k with
  | zero => cases kind <;> rfl
  | succ k ih =>
    have lifted := lift_width 1 1 (rotateBox k kind) ih
    have positive : 0 < arity kind := by cases kind <;> decide
    change widths 0 (.birth 0 :: (rotateBox k kind).map (liftEvent 1) ++ [.death 0]) = _
    simp only [widths,usable,decide_true,↓reduceIte,after,Nat.zero_add,widths_append]
    simp only [Nat.add_zero] at lifted
    rw [lifted]
    simp [widths,usable,after]; omega

theorem splice_width {A m xs todo cmds final} (h : @Splices A m xs todo cmds final) :
    widths xs.length (cmds.flatMap Macro.events) = some final.length := by
  induction h with
  | finish => rfl
  | @attach p u s dp b ds l r more final row _ ih =>
    have len := congrArg List.length row
    have ar := b.size
    simp at len
    have born := lift_width (p.length+1) s.length (rotateBox l.length b.kind) (rotate_width _ _)
    simp at born
    simp only [List.flatMap_cons,Macro.events,List.singleton_append]
    rw [widths_append]
    simp only [List.length_append,List.length_cons]
    rw [show p.length + (s.length+1) = p.length+1+s.length by omega, born]
    have enough : p.length+2 ≤ p.length+1+arity b.kind+s.length := by omega
    simp only [Option.some_bind,widths,usable,decide_eq_true enough,↓reduceIte,after]
    rw [show p.length + 1 + arity b.kind + s.length - 2 = (p ++ (r++l) ++ s).length by simp; omega]
    exact ih

theorem cap_width {A m off xs p} (h : @CapPlan A m off xs p) (suffix : Nat) :
    widths (off+xs.length+suffix) (p.map Event.death) = some (off+suffix) := by
  induction h generalizing suffix with
  | empty => simp [widths]
  | @nested a xs ys o p q _ _ il ir =>
    simp only [List.length_cons,List.length_append,List.map_append,List.map_cons,widths_append]
    have hpre := il (1+ys.length+suffix)
    rw [show o + (xs.length + (ys.length+1) + 1) + suffix =
        o+1+xs.length+(1+ys.length+suffix) by omega, hpre]
    have enough : o+2 ≤ o+1+(1+ys.length+suffix) := by omega
    simp only [Option.some_bind,widths,usable,decide_eq_true enough,↓reduceIte,after]
    rw [show o + 1 + (1 + ys.length + suffix) - 2 = o+ys.length+suffix by omega]
    exact ir suffix

theorem cap_final {A m off xs p} (h : @CapPlan A m off xs p) (nonempty : xs ≠ []) :
    ∃ init, p = init++[off] := by
  induction h with
  | empty => contradiction
  | @nested a xs ys o p q _ right _ ir =>
    by_cases emp : ys = []
    · have hlen := cap_count right
      rw [emp] at hlen
      have eqv : q = [] := List.length_eq_zero_iff.mp (by simp at hlen; omega)
      exact ⟨p,by simp [eqv]⟩
    · obtain ⟨init,hi⟩ := ir emp
      exact ⟨p++o::init,by simp [hi,List.append_assoc]⟩

theorem splice_lower {A m xs todo cmds final} (h : @Splices A m xs todo cmds final) :
    xs.length ≤ final.length := by
  induction h with
  | finish => exact Nat.le_refl _
  | @attach p u s dp b ds l r more final row _ ih =>
    have len := congrArg List.length row
    have ar := b.size
    have low : 2 ≤ arity b.kind := by cases b.kind <;> decide
    simp at len ih ⊢; omega

def constantWord (yes : Bool) : List Macro :=
  let circle := [Macro.box 0 .mark 0 0,.join 0]
  if yes then circle else circle++circle

/-- Return none exactly for a failure of the assembly checks. A disconnected
unresolved diagram is explicitly represented by two closed circles. Fixed
two- and six-terminal boxes have no choices and are compiled uniformly. -/
def compileDisks {A} [DecidableEq A] (m : A → A) : List (Disk A) → Option (List Macro)
  | [] => some (constantWord false)
  | b::bs =>
    match grow m bs.length b.pins bs with
    | .fuelExhausted => none
    | .disconnected => some (constantWord false)
    | .success cmds final => do
      let caps ← capPositions m final.length 0 final
      return .box b.id b.kind 0 0 :: cmds ++ caps.map Macro.join

theorem successful_plan {A} [DecidableEq A] {m : A → A} (b : Disk A) (bs : List (Disk A))
    {cmds final} (done : grow m bs.length b.pins bs = .success cmds final)
    (residual : Matching m final) :
    ∃ caps, compileDisks m (b::bs) =
      some (.box b.id b.kind 0 0 :: cmds ++ caps.map Macro.join) ∧
      Splices m b.pins bs cmds final ∧ CapPlan m 0 final caps := by
  obtain ⟨caps,ok,witness⟩ := plane_caps_complete residual 0 final.length (Nat.le_refl _)
  have splice := growth_correct m b.pins bs bs.length (Nat.le_refl _)
  rw [done] at splice
  exact ⟨caps,by simp [compileDisks,done,ok],splice,witness⟩

private theorem final_form (a : Nat) (init : List Event)
    (ok : widths a (init++[.death 0]) = some 0) : WellFormed a (init++[.death 0]) := by
  induction init generalizing a with
  | nil =>
    have le : 2 ≤ a := by
      by_cases h : 2 ≤ a
      · exact h
      · simp [widths,usable,h] at ok
    simp [widths,usable,le,after] at ok
    exact ⟨by omega,rfl⟩
  | cons e init ih =>
    have use : usable a e = true := by cases h : usable a e <;> simp_all [widths]
    have follow := ih (a := after a e) (by simpa [widths,use] using ok)
    cases eqv : init++[Event.death 0] with
    | nil => simp at eqv
    | cons f fs =>
      simp only [List.cons_append,eqv,WellFormed]
      exact ⟨use,eqv ▸ follow⟩

private theorem join_events (caps : List Nat) :
    (caps.map Macro.join).flatMap Macro.events = caps.map Event.death := by
  induction caps with
  | nil => rfl
  | cons i cs ih => simp [Macro.events,ih]

def assembled {A} (b : Disk A) (cmds : List Macro) (caps : List Nat) : List Event :=
  (.box b.id b.kind 0 0 :: (cmds ++ caps.map Macro.join)).flatMap Macro.events

theorem assembled_valid {A m} {b : Disk A} {bs cmds final caps}
    (s : Splices m b.pins bs cmds final) (c : CapPlan m 0 final caps) :
    WellFormed 0 (assembled b cmds caps) ∧
    (assembled b cmds caps).length ≤ 32*(bs.length+1) := by
  have size := splice_bounds s
  have capSize := cap_count c
  have lower := splice_lower s
  have ba := b.size
  have small : 2 ≤ arity b.kind ∧ arity b.kind ≤ 10 ∧ (boxEvents b.kind).length ≤ 6 := by
    cases b.kind <;> decide
  have eqv : assembled b cmds caps =
      (rotateBox 0 b.kind).map (liftEvent 0) ++ cmds.flatMap Macro.events ++ caps.map Event.death := by
    simp [assembled,Macro.events,join_events,List.append_assoc]
  rw [eqv]
  have initial := lift_width 0 0 _ (rotate_width b.kind 0)
  simp at initial
  have sw := splice_width s
  have cw := cap_width c 0
  simp at cw
  have zero : widths 0 (((rotateBox 0 b.kind).map (liftEvent 0) ++ cmds.flatMap Macro.events) ++ caps.map Event.death) = some 0 := by
    simp [widths_append,initial,← ba,sw,cw]
  constructor
  · obtain ⟨init,he⟩ := cap_final c (fun eqv => by rw [eqv] at lower; change b.pins.length ≤ 0 at lower; omega)
    rw [he,List.map_append] at zero ⊢
    simp only [List.map_cons,List.map_nil,List.append_assoc] at zero ⊢
    simpa [List.append_assoc] using final_form 0
      ((rotateBox 0 b.kind).map (liftEvent 0) ++ cmds.flatMap Macro.events ++ init.map Event.death)
      (by simpa only [List.append_assoc] using zero)
  · simp only [List.length_append,List.length_map,rotateBox]; omega

theorem constant_valid (yes : Bool) :
    WellFormed 0 ((constantWord yes).flatMap Macro.events) := by
  cases yes <;> simp [constantWord,Macro.events,rotateBox,boxEvents,liftEvent,WellFormed,after,usable]

end DiceReduction.Plane