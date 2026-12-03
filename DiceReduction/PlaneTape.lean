import DiceReduction.PlaneCertification
import DiceReduction.StripCorrect

namespace DiceReduction.Plane
open Strip StrandCounts

def tagged (cmd : Macro) : List (Nat×Event) := match cmd with
  | .box id _ _ _ => cmd.events.map (fun e => (id,e))
  | .join i => [(0,.death i)]

def switchIds : List (Nat×Event) → List Nat
  | [] => []
  | (id,.switch _)::more => id::switchIds more
  | _::more => switchIds more

def evalTags (mode : Nat→Bool) (tags : List (Nat×Event)) (f : State) : State :=
  tags.foldl (fun g t => act (mode t.1) t.2 g) f

theorem tags_agree (mode : Nat→Bool) (cmds : List Macro) (f : State) :
    evalTags mode (cmds.flatMap tagged) f = realRun mode cmds f := by
  induction cmds generalizing f with
  | nil => rfl
  | cons cmd cs ih =>
    change evalTags mode (tagged cmd ++ cs.flatMap tagged) f = realRun mode cs (realStep mode cmd f)
    rw [show evalTags mode (tagged cmd ++ cs.flatMap tagged) f =
      evalTags mode (cs.flatMap tagged) (evalTags mode (tagged cmd) f) by simp [evalTags,List.foldl_append]]
    rw [ih]
    cases cmd <;> simp [tagged,evalTags,realStep,Macro.events,run,List.foldl_map,act,Function.comp_def]

theorem erase_tags (cmds : List Macro) :
    (cmds.flatMap tagged).map Prod.snd = cmds.flatMap Macro.events := by
  induction cmds with
  | nil => rfl
  | cons cmd cs ih =>
    cases cmd <;> simp [tagged,Macro.events,List.map_map,Function.comp_def,ih]

theorem tape_for (tags : List (Nat×Event)) (mode : Nat→Bool) (tail : List Bool) (f : State) :
    abstractRun ((switchIds tags).map mode ++ tail) (tags.map Prod.snd) f = evalTags mode tags f := by
  induction tags generalizing f with
  | nil => rfl
  | cons t more ih =>
    obtain ⟨id,e⟩ := t
    cases e <;> exact ih _

private theorem equiv_tags (tags : List (Nat×Event)) (a b : Nat→Bool)
    (same : ∀ id∈switchIds tags, a id = b id) (f : State) : evalTags a tags f = evalTags b tags f := by
  induction tags generalizing f with
  | nil => rfl
  | cons t more ih =>
    obtain ⟨id,e⟩ := t
    cases e with
    | birth _ | death _ => exact ih same _
    | switch i =>
      have eqv := same id (by simp [switchIds])
      change evalTags a more (act (a id) (.switch i) f) = _
      rw [eqv]; exact ih (fun j hj => same j (List.mem_cons_of_mem _ hj)) _

theorem every_tape (tags : List (Nat×Event)) (fresh : (switchIds tags).Nodup) (bits : List Bool) :
    ∃ mode : Nat→Bool, ∀ f, abstractRun bits (tags.map Prod.snd) f = evalTags mode tags f := by
  induction tags generalizing bits with
  | nil => exact ⟨fun _ => false,fun _ => rfl⟩
  | cons t more ih =>
    obtain ⟨id,e⟩ := t
    cases e with
    | birth i | death i =>
      obtain ⟨mode,agree⟩ := ih fresh bits
      exact ⟨mode,fun f => agree _⟩
    | switch i =>
      have ⟨freshID,nd⟩ := List.nodup_cons.mp fresh
      obtain ⟨mode,h⟩ := ih nd bits.tail
      let updated := fun j => if j=id then bits.headD false else mode j
      have agreed (j) (hj : j ∈ switchIds more) : mode j = updated j := by
        have ne : j ≠ id := fun eqv => freshID (eqv ▸ hj)
        simp [updated,ne]
      refine ⟨updated,?_⟩; intro f
      change abstractRun bits.tail (more.map Prod.snd) (atLane i (switchAction (bits.headD false)) f) = _
      rw [h, equiv_tags more mode updated agreed]
      simp [evalTags,act,updated]

private theorem ids_append (xs ys : List (Nat×Event)) :
    switchIds (xs++ys) = switchIds xs ++ switchIds ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => obtain ⟨i,e⟩ := x; cases e <;> simp [switchIds,ih]

private theorem ids_lift (id k : Nat) (xs : List Event) :
    switchIds ((xs.map (liftEvent k)).map (fun e => (id,e))) = switchIds (xs.map (fun e => (id,e))) := by
  induction xs with
  | nil => rfl
  | cons e xs ih => cases e <;> simp only [List.map_cons,liftEvent,switchIds,ih]

theorem box_ids (id : Nat) (k : BoxKind) (q i : Nat) :
    switchIds (tagged (.box id k q i)) = if k=.binary then [id] else [] := by
  unfold tagged Macro.events
  rw [ids_lift]
  induction q with
  | zero => cases k <;> rfl
  | succ q ih => simpa only [rotateBox,wrap,List.map_cons,List.map_append,List.map_nil,switchIds,ids_append,ids_lift,List.append_nil] using ih

def identifiers {A} (ds : List (Disk A)) : List Nat :=
  ds.filterMap (fun d => if d.kind = .binary then some d.id else none)

theorem marked_ids {A} (marks : List (Marked A)) :
    switchIds ((marks.map Marked.erase).flatMap tagged) = identifiers (diskList marks) := by
  induction marks with
  | nil => rfl
  | cons mark more ih =>
    cases mark with
    | put d q i =>
      simp only [List.map_cons,List.flatMap_cons,Marked.erase,ids_append,box_ids,ih,diskList]
      cases h : d.kind <;> simp [identifiers,h]
    | tie x y i => simpa [Marked.erase,diskList,tagged,switchIds] using ih

/-- An arbitrary physical sweep tape and an independent assignment to the
named input disks give precisely the same set of strip evaluations. -/
theorem existential_tapes {A} (marks : List (Marked A)) (disks : List (Disk A))
    (order : (diskList marks).Perm disks) (unique : (identifiers disks).Nodup) (f : State)
    (criterion : Nat → Prop) :
    (∃ bits, criterion (abstractRun bits ((marks.map Marked.erase).flatMap Macro.events) f [])) ↔
    ∃ mode, criterion (realRun mode (marks.map Marked.erase) f []) := by
  let cmds := marks.map Marked.erase
  have distinct : (switchIds (cmds.flatMap tagged)).Nodup := by
    rw [show cmds = marks.map Marked.erase by rfl,marked_ids]
    exact (order.filterMap _).symm.nodup unique
  rw [← erase_tags cmds]
  constructor
  · rintro ⟨bits,h⟩
    obtain ⟨mode,equiv⟩ := every_tape _ distinct bits
    rw [equiv,tags_agree] at h
    exact ⟨mode,h⟩
  · rintro ⟨mode,h⟩
    refine ⟨(switchIds (cmds.flatMap tagged)).map mode,?_⟩
    have equiv := tape_for (cmds.flatMap tagged) mode [] f
    simp only [List.append_nil,tags_agree] at equiv
    rw [equiv]; exact h

private theorem emulate {cmds : List Macro} (uniq : (switchIds (cmds.flatMap tagged)).Nodup)
    (f : State) : (∃ bits, abstractRun bits (cmds.flatMap Macro.events) f [] = 2) ↔
      ∃ mode, realRun mode cmds f [] = 2 := by
  rw [← erase_tags cmds]
  constructor
  · rintro ⟨bits,h⟩
    obtain ⟨mode,ev⟩ := every_tape _ uniq bits
    rw [ev,tags_agree] at h; exact ⟨mode,h⟩
  · rintro ⟨mode,h⟩
    refine ⟨(switchIds (cmds.flatMap tagged)).map mode,?_⟩
    simpa only [List.append_nil,tags_agree] using
      (congrFun (tape_for (cmds.flatMap tagged) mode [] f) []).trans (by simpa [tags_agree] using h)

/-- The contract in terms of §5's precise independent per-switch bit tape. -/
theorem strip_tape_iff {A B} [DecidableEq A] [DecidableEq B] (root : A)
    (m : A → A) (face : A → B) (faces : List B) (b : Disk A) (bs : List (Disk A))
    (unique : faces.Nodup) (plane : Cellular m face faces b.pins bs)
    (all : ∀ x, x ∈ allEnds b.pins bs) (idUnique : (identifiers (b::bs)).Nodup) :
    ∃ cmds, compileDisks m (b::bs) = some cmds ∧ WellFormed 0 (cmds.flatMap Macro.events) ∧
      (cmds.flatMap Macro.events).length ≤ 32*(bs.length+1) ∧
      ((∃ bits, abstractRun bits (cmds.flatMap Macro.events) (delta []) [] = 2) ↔
       ∃ mode, Mono root m (b::bs) mode) := by
  obtain ⟨cmds,computed,wf,sz,sem⟩ := compile_plane_semantics root m face faces b bs unique plane all
  refine ⟨cmds,computed,wf,sz,?_⟩
  have result := growth_correct m b.pins bs bs.length (Nat.le_refl _)
  have fresh : (switchIds (cmds.flatMap tagged)).Nodup := by
    cases hg : grow m bs.length b.pins bs with
    | fuelExhausted => simp [hg] at result
    | disconnected =>
      simp [compileDisks,hg] at computed; subst cmds
      exact List.Pairwise.nil
    | success more final =>
      rw [hg] at result
      obtain ⟨caps,hcmd,splices,cl⟩ := successful_plan (m:=m) b bs hg (splices_planar unique plane result)
      obtain ⟨marks,erase,_,boxes,_,_,_⟩ := whole_trace b bs splices cl plane.distinct
      rw [hcmd] at computed
      cases computed
      rw [← erase,marked_ids]
      exact (boxes.filterMap _).symm.nodup idUnique
  rw [emulate fresh]
  exact exists_congr sem

end DiceReduction.Plane