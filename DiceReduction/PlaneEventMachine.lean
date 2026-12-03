import DiceReduction.PlaneMachine

namespace DiceReduction.Plane.Machine
open Verifier Strip

def mapOnto {A B} (f : A → B) : List A → List B → Proc (List B)
  | [], dst => .ret dst
  | a::xs, dst => .call (fun _ => mapOnto f xs dst) (fun ys => .ret (f a::ys))

theorem eval_onto {A B} (f : A → B) (xs : List A) (dst : List B) :
    Eval (mapOnto f xs dst) (2*xs.length) (xs.map f ++ dst) := by
  induction xs with
  | nil => exact .ret _
  | cons a xs ih => simpa [Nat.mul_add] using (Eval.call (p:=fun _ => mapOnto f xs dst)
      (f:=fun zs => .ret (f a::zs)) ih (.ret _))

def rotateP (k : BoxKind) : Nat → Proc (List Event)
  | 0 => .ret (boxEvents k)
  | q+1 =>
    .call (fun _ => rotateP k q) fun ws =>
    .call (fun _ => mapOnto (liftEvent 1) ws [.death 0]) fun tail =>
    .ret (.birth 0::tail)

theorem eval_rotate (k : BoxKind) (q : Nat) (room : q ≤ N) :
    ∃ t ≤ q*(4*N+16), Eval (rotateP k q) t (rotateBox q k) := by
  induction q with
  | zero => exact ⟨0,Nat.zero_le _,.ret _⟩
  | succ q ih =>
    obtain ⟨t,ht,run⟩ := ih (by omega)
    have len := rotated_size k q
    have base : (boxEvents k).length ≤ 6 := by cases k <;> decide
    refine ⟨t+(2*(rotateBox q k).length+0+2)+2,?_,?_⟩
    · have eq : (q+1)*(4*N+16) = q*(4*N+16)+(4*N+16) := Nat.succ_mul ..
      omega
    · unfold rotateP
      apply Eval.call run
      exact Eval.call (n:=2*(rotateBox q k).length) (m:=0)
        (b:=(rotateBox q k).map (liftEvent 1) ++ [.death 0]) (eval_onto ..) (.ret _)

def emitOne : Macro → List Event → Proc (List Event)
  | .join off,dst => .ret (.death off::dst)
  | .box _ k q off,dst =>
    .call (fun _ => rotateP k q) (fun ws => mapOnto (liftEvent off) ws dst)

def emitUnit (N : Nat) := N*(4*N+16)+2*N+4

theorem eval_one (cmd : Macro) (dst : List Event) (room : cmd.events.length ≤ N) :
    ∃ t ≤ emitUnit N, Eval (emitOne cmd dst) t (cmd.events++dst) := by
  cases cmd with
  | join i => exact ⟨0,Nat.zero_le _,.ret _⟩
  | box id k q off =>
    simp only [Macro.events,List.length_map] at room
    have len := rotated_size k q
    have qb : q ≤ N := by omega
    obtain ⟨t,ht,run⟩ := eval_rotate k q qb
    have hi := Nat.le_trans ht (Nat.mul_le_mul_right (4*N+16) qb)
    exact ⟨t+2*(rotateBox q k).length+2,by unfold emitUnit; omega,
      Eval.call (p:=fun _ => rotateP k q) (f:=fun ws => mapOnto (liftEvent off) ws dst) run (eval_onto ..)⟩

def emitP : List Macro → Proc (List Event)
  | [] => .ret []
  | c::cs => .call (fun _ => emitP cs) (fun tail => emitOne c tail)

theorem eval_emit (cs : List Macro) (room : (cs.flatMap Macro.events).length ≤ N) :
    ∃ t ≤ cs.length*(emitUnit N+2), Eval (emitP cs) t (cs.flatMap Macro.events) := by
  induction cs with
  | nil => exact ⟨0,Nat.zero_le _,.ret _⟩
  | cons c cs ih =>
    simp only [List.flatMap_cons,List.length_append] at room
    obtain ⟨t,ht,tail⟩ := ih (by omega)
    obtain ⟨j,hj,head⟩ := eval_one c (cs.flatMap Macro.events) (by omega : c.events.length ≤ N)
    exact ⟨t+j+2,by simp [Nat.succ_mul]; omega,
      Eval.call (p:=fun _ => emitP cs) (f:=fun ys => emitOne c ys) tail head⟩

private theorem emit_positive (cmd : Macro) : 0 < cmd.events.length := by
  cases cmd with
  | join => exact Nat.zero_lt_succ _
  | box id k q off =>
    simp only [Macro.events,List.length_map,rotated_size]
    cases k <;> simp [boxEvents] <;> omega

private theorem count_macros (cs : List Macro) : cs.length ≤ (cs.flatMap Macro.events).length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons a cs ih =>
    have := emit_positive a
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

private theorem join_size (caps : List Nat) :
    ((caps.map Macro.join).flatMap Macro.events).length = caps.length := by
  induction caps with
  | nil => rfl
  | cons a cs ih => simpa [List.flatMap_cons,Macro.events] using ih

theorem compiled_size {A} [DecidableEq A] {m : A → A} {ds : List (Disk A)} {cs : List Macro}
    (h : compileDisks m ds = some cs) : (cs.flatMap Macro.events).length ≤ 40*(ds.length+1) := by
  cases ds with
  | nil =>
    simp [compileDisks] at h
    subst cs
    exact (by decide : ((constantWord false).flatMap Macro.events).length ≤ 40)
  | cons b bs =>
    cases gr : grow m bs.length b.pins bs with
    | fuelExhausted => simp [compileDisks,gr] at h
    | disconnected =>
      simp [compileDisks,gr] at h
      subst cs
      have small : ((constantWord false).flatMap Macro.events).length = 4 := by decide
      rw [small]; simp; omega
    | success cmds final =>
      cases hp : capPositions m final.length 0 final with
      | none => simp [compileDisks,gr,hp] at h
      | some caps =>
        simp [compileDisks,gr,hp] at h
        subst cs
        have cert := growth_correct m b.pins bs bs.length (Nat.le_refl _)
        rw [gr] at cert
        obtain ⟨_,flen,elen⟩ := splice_bounds cert
        have caplen := caps_size final.length 0 final hp
        have boxlen : (boxEvents b.kind).length ≤ 6 := by cases b.kind <;> decide
        have ar := arity_bound b.kind
        rw [←b.size] at ar
        simp only [List.flatMap_cons,Macro.events,List.flatMap_append,List.length_append,
          List.length_map,rotateBox,join_size,List.length_cons]
        omega

def diskEventsP {A} [DecidableEq A] (mp : A → Proc A) (ds : List (Disk A)) :
    Proc (Option (List Event)) :=
  .call (fun _ => compileP mp ds) fun
    | none => .ret none
    | some cs => .call (fun _ => emitP cs) (fun es => .ret (some es))

def eventClock (M D : Nat) := diskClock M D + (40*(D+1))*(emitUnit (40*(D+1))+2)+5

theorem eval_disk_events {A} [DecidableEq A] {m : A → A} {mp : A → Proc A}
    (mate : ∀ a, ∃ t ≤ M, Eval (mp a) t (m a)) (ds : List (Disk A)) :
    ∃ t ≤ eventClock M ds.length, Eval (diskEventsP mp ds) t
      ((compileDisks m ds).map (·.flatMap Macro.events)) := by
  obtain ⟨t,ht,r⟩ := eval_compile mate ds
  cases h : compileDisks m ds with
  | none =>
    rw [h] at r
    exact ⟨t+0+2,by unfold eventClock; omega,
      Eval.call (n:=t) (m:=0) (b:=none) r (.ret _)⟩
  | some cs =>
    rw [h] at r
    have sz := compiled_size h
    obtain ⟨k,hk,ev⟩ := eval_emit cs sz
    have bound := Nat.mul_le_mul_right (emitUnit (40*(ds.length+1))+2)
      (Nat.le_trans (count_macros cs) sz)
    refine ⟨t+(k+0+2)+2,by unfold eventClock; omega,?_⟩
    unfold diskEventsP
    apply Eval.call r
    exact Eval.call (n:=k) (m:=0) (b:=cs.flatMap Macro.events) ev (.ret _)

theorem disk_events_machine (table : List Nat) (ds : List (Disk Nat)) :
    ∃ t ≤ eventClock table.length ds.length+1, Executes step
      (.run (diskEventsP (fun i => mateTableAux i table i) ds) .nil) t
      ((compileDisks (fun i => table[i]?.getD i) ds).map (·.flatMap Macro.events)) := by
  obtain ⟨t,ht,r⟩ := eval_disk_events (fun i => eval_mateAux i table i) ds
  exact ⟨t+1,by omega,r.exec⟩

end DiceReduction.Plane.Machine
