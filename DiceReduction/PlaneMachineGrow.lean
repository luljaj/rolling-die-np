import DiceReduction.PlaneMachineSearch
import DiceReduction.PlaneSweep

namespace DiceReduction.Plane.Machine
open Verifier

private structure Prepared (A : Type) where
  ends : List A
  todo : List (Disk A)
  first : Macro
  second : Macro

private def prepare {A} (h : Attachment A) : Proc (Prepared A) :=
  .call (fun _ => lenP h.pre 0) fun off =>
  .call (fun _ => lenP h.info.info.pre 0) fun turns =>
  .call (fun _ => appendP h.info.info.post h.info.info.pre) fun center =>
  .call (fun _ => appendP h.pre center) fun front =>
  .call (fun _ => appendP front h.post) fun ends =>
  .call (fun _ => appendP h.info.pre h.info.post) fun rest =>
  .ret ⟨ends,rest,.box h.info.val.id h.info.val.kind turns (off+1),.join off⟩

private def prepValue {A} (h : Attachment A) : Prepared A :=
  ⟨openEnds h,remaining h,.box h.info.val.id h.info.val.kind h.info.info.pre.length (h.pre.length+1),
   .join h.pre.length⟩

private theorem eval_prepare {A} [DecidableEq A] {m : A → A} {xs ds} {h : Attachment A}
    (hit : attachment m xs ds = some h) (room : xs.length+10*ds.length ≤ N) :
    ∃ t ≤ 7*N+70, Eval (prepare h) t (prepValue h) := by
  obtain ⟨ex,dx,px⟩ := attach_spec hit
  have es := congrArg List.length ex
  have boxes := congrArg List.length dx
  have pins := congrArg List.length px
  have ar := arity_bound h.info.val.kind
  rw [←h.info.val.size] at ar
  simp only [List.length_append,List.length_cons] at es boxes pins
  let c := h.info.info.post ++ h.info.info.pre
  let f := h.pre ++ c
  have a := Eval.call (p:=fun _ => appendP h.info.pre h.info.post)
    (f:=fun rest => .ret (Prepared.mk (f++h.post) rest
      (.box h.info.val.id h.info.val.kind h.info.info.pre.length (h.pre.length+1))
      (.join h.pre.length))) (eval_append ..) (.ret _)
  have b := Eval.call (p:=fun _ => appendP f h.post) (f:=fun ends =>
    .call (fun _ => appendP h.info.pre h.info.post) (fun rest =>
      .ret (Prepared.mk ends rest (.box h.info.val.id h.info.val.kind h.info.info.pre.length
        (h.pre.length+1)) (.join h.pre.length)))) (eval_append ..) a
  refine ⟨h.pre.length+(h.info.info.pre.length+(2*h.info.info.post.length+
    (2*h.pre.length+(2*f.length+(2*h.info.pre.length+0+2)+2)+2)+2)+2)+2,?_,?_⟩
  · dsimp [f,c]
    simp only [List.length_append]
    omega
  · unfold prepare prepValue openEnds remaining
    apply Eval.call (by simpa using eval_len h.pre 0)
    apply Eval.call (by simpa using eval_len h.info.info.pre 0)
    apply Eval.call (eval_append ..)
    apply Eval.call (eval_append ..)
    exact b

def growP {A} [DecidableEq A] (mp : A → Proc A) :
    Nat → List A → List (Disk A) → Proc (Growth A)
  | _,xs,[] => .ret (.success [] xs)
  | 0,_,_::_ => .ret .fuelExhausted
  | n+1,xs,b::bs =>
    .call (fun _ => attachP mp xs (b::bs)) fun
      | none => .ret .disconnected
      | some h => .call (fun _ => prepare h) fun data =>
          .call (fun _ => growP mp n data.ends data.todo) fun
            | .success cmds ys => .ret (.success (data.first::data.second::cmds) ys)
            | .disconnected => .ret .disconnected
            | .fuelExhausted => .ret .fuelExhausted

def growRound (M N : Nat) := N*(M+44*N+6)+7*N+76

theorem eval_grow {A} [DecidableEq A] {m : A → A} {mp : A → Proc A}
    (mate : ∀ a, ∃ t ≤ M, Eval (mp a) t (m a)) (fuel : Nat) (xs : List A) (ds : List (Disk A))
    (room : xs.length+10*ds.length ≤ N) :
    ∃ t ≤ fuel*growRound M N, Eval (growP mp fuel xs ds) t (grow m fuel xs ds) := by
  induction fuel generalizing xs ds with
  | zero =>
    cases ds <;> exact ⟨0,Nat.zero_le _,.ret _⟩
  | succ fuel ih =>
    cases ds with
    | nil => exact ⟨0,Nat.zero_le _,.ret _⟩
    | cons b bs =>
      obtain ⟨a,ha,ea⟩ := eval_attach mate xs (b::bs)
      have hab : a ≤ N*(M+44*N+6) := Nat.le_trans ha (Nat.mul_le_mul (by omega) (by omega))
      cases hit : attachment m xs (b::bs) with
      | none =>
        rw [hit] at ea
        refine ⟨a+0+2,?_,?_⟩
        · rw [Nat.succ_mul]; unfold growRound; omega
        · simp only [growP,grow,hit]
          refine Eval.call (n:=a) (m:=0) (b:=none) ?_ ?_
          · exact ea
          · exact .ret _
      | some h =>
        rw [hit] at ea
        obtain ⟨hx,hd,hp⟩ := attach_spec hit
        have es := congrArg List.length hx
        have boxes := congrArg List.length hd
        have pins := congrArg List.length hp
        have ar := arity_bound h.info.val.kind
        rw [←h.info.val.size] at ar
        have room' : (openEnds h).length+10*(remaining h).length ≤ N := by
          simp only [openEnds,remaining,List.length_append,List.length_cons] at *
          omega
        obtain ⟨c,hc,ec⟩ := ih (openEnds h) (remaining h) room'
        obtain ⟨p,hp,ep⟩ := eval_prepare hit room
        refine ⟨a+(p+(c+0+2)+2)+2,?_,?_⟩
        · rw [Nat.succ_mul]
          unfold growRound at *
          omega
        · simp only [growP,grow,hit]
          apply Eval.call ea
          apply Eval.call ep
          refine Eval.call (n:=c) (m:=0) (b:=grow m fuel (openEnds h) (remaining h)) ?_ ?_
          · exact ec
          · cases grow m fuel (openEnds h) (remaining h) <;> exact .ret _

end DiceReduction.Plane.Machine
