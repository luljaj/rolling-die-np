import DiceReduction.PlaneMachineCaps

namespace DiceReduction.Plane.Machine
open Verifier Strip

def mapP {A B} (f : A → B) : List A → Proc (List B)
  | [] => .ret []
  | x::xs => .call (fun _ => mapP f xs) (fun ys => .ret (f x::ys))

theorem eval_map {A B} (f : A → B) (xs : List A) : Eval (mapP f xs) (2*xs.length) (xs.map f) := by
  induction xs with
  | nil => exact .ret _
  | cons x xs ih => simpa [Nat.mul_add] using (Eval.call (p:=fun _ => mapP f xs)
      (f:=fun zs => .ret (f x::zs)) ih (.ret _))

def compileP {A} [DecidableEq A] (mp : A → Proc A) : List (Disk A) → Proc (Option (List Macro))
  | [] => .ret (some (constantWord false))
  | b::bs =>
    .call (fun _ => lenP bs 0) fun n =>
    .call (fun _ => growP mp n b.pins bs) fun
      | .fuelExhausted => .ret none
      | .disconnected => .ret (some (constantWord false))
      | .success cmds final =>
        .call (fun _ => lenP final 0) fun f =>
        .call (fun _ => capP mp f 0 final) fun
          | none => .ret none
          | some caps => .call (fun _ => mapP Macro.join caps) fun joins =>
            .call (fun _ => appendP cmds joins) fun tail =>
              .ret (some (.box b.id b.kind 0 0::tail))

def diskClock (M d : Nat) :=
  let N := 10*d
  d*growRound M N + N*capRound M N + 5*N + 5*d+12

theorem eval_compile {A} [DecidableEq A] {m : A → A} {mp : A → Proc A}
    (mate : ∀ a, ∃ t ≤ M, Eval (mp a) t (m a)) (ds : List (Disk A)) :
    ∃ t ≤ diskClock M ds.length, Eval (compileP mp ds) t (compileDisks m ds) := by
  cases ds with
  | nil => exact ⟨0,Nat.zero_le _,.ret _⟩
  | cons b bs =>
    let N := 10*(b::bs).length
    have ar := arity_bound b.kind
    rw [←b.size] at ar
    have room : b.pins.length+10*bs.length ≤ N := by simp [N,Nat.mul_add]; omega
    obtain ⟨g,hg,eg⟩ := eval_grow mate bs.length b.pins bs room
    have gb : g ≤ (b::bs).length *growRound M N :=
      Nat.le_trans hg (Nat.mul_le_mul_right _ (by simp))
    have eb : Eval (lenP bs 0) bs.length bs.length := by simpa using eval_len bs 0
    cases growth : grow m bs.length b.pins bs with
    | disconnected =>
      rw [growth] at eg
      refine ⟨bs.length+(g+0+2)+2,?_,?_⟩
      · change _ ≤ (b::bs).length*growRound M N + N*capRound M N + 5*N + 5*(b::bs).length+12
        simp only [List.length_cons] at gb ⊢; omega
      · simp only [compileP,compileDisks,growth]
        apply Eval.call eb
        exact Eval.call (n:=g) (m:=0) (b:=(Growth.disconnected : Growth A)) eg (.ret _)
    | fuelExhausted =>
      have cert := growth_correct m b.pins bs bs.length (Nat.le_refl _)
      simp [growth] at cert
    | success cmds final =>
      rw [growth] at eg
      have cert := growth_correct m b.pins bs bs.length (Nat.le_refl _)
      rw [growth] at cert
      obtain ⟨cmdlen,flen,_⟩ := splice_bounds cert
      have fit : final.length ≤ N := by omega
      obtain ⟨k,hk,ec⟩ := eval_caps mate final.length 0 final fit
      have cb := Nat.le_trans hk (Nat.mul_le_mul_right (capRound M N) fit)
      have ef : Eval (lenP final 0) final.length final.length := by simpa using eval_len final 0
      cases cap : capPositions m final.length 0 final with
      | none =>
        rw [cap] at ec
        refine ⟨bs.length+(g+(final.length+(k+0+2)+2)+2)+2,?_,?_⟩
        · change _ ≤ (b::bs).length*growRound M N + N*capRound M N + 5*N + 5*(b::bs).length+12
          simp only [List.length_cons] at gb ⊢; omega
        · simp [compileP,compileDisks,growth,cap]
          apply Eval.call eb; apply Eval.call eg; apply Eval.call ef
          exact Eval.call (n:=k) (m:=0) (b:=none) ec (.ret _)
      | some caps =>
        rw [cap] at ec
        have clen := caps_size final.length 0 final cap
        refine ⟨bs.length+(g+(final.length+(k+(2*caps.length+(2*cmds.length+0+2)+2)+2)+2)+2)+2,?_,?_⟩
        · change _ ≤ (b::bs).length*growRound M N + N*capRound M N + 5*N + 5*(b::bs).length+12
          simp only [List.length_cons] at gb ⊢; omega
        · simp [compileP,compileDisks,growth,cap]
          apply Eval.call eb; apply Eval.call eg; apply Eval.call ef; apply Eval.call ec
          apply Eval.call (eval_map Macro.join caps)
          exact Eval.call (n:=2*cmds.length) (m:=0) (b:=cmds++caps.map Macro.join)
            (eval_append ..) (.ret _)

/-- For numerical pin names and an explicit mate table, no mate oracle is
needed. The machine computes the reference compiler, including rejections. -/
theorem compile_machine (table : List Nat) (ds : List (Disk Nat)) :
    ∃ t ≤ diskClock table.length ds.length + 1, Executes step
      (.run (compileP (fun i => mateTableAux i table i) ds) .nil) t
      (compileDisks (fun i => table[i]?.getD i) ds) := by
  obtain ⟨t,ht,ev⟩ := eval_compile (fun i => eval_mateAux i table i) ds
  exact ⟨t+1,by omega,ev.exec⟩

end DiceReduction.Plane.Machine
