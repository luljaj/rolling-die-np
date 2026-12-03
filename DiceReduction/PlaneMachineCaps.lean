import DiceReduction.PlaneMachineGrow

namespace DiceReduction.Plane.Machine
open Verifier

def splitP {A} [DecidableEq A] (target : A) : List A → Proc (Option (List A × List A))
  | [] => .ret none
  | a::xs => if a=target then .ret (some ([],xs)) else
      .call (fun _ => splitP target xs) (fun r => .ret (r.map fun p => (a::p.1,p.2)))

theorem eval_split {A} [DecidableEq A] (a : A) (xs : List A) :
    ∃ t ≤ 2*xs.length, Eval (splitP a xs) t (splitAtMate a xs) := by
  induction xs with
  | nil => exact ⟨0,by simp,.ret _⟩
  | cons b xs ih =>
    by_cases eq : b=a
    · exact ⟨0,Nat.zero_le _,by simp [splitP,splitAtMate,eq]; exact .ret _⟩
    · obtain ⟨t,ht,r⟩ := ih
      refine ⟨t+0+2,by simp; omega,?_⟩
      simp [splitP,splitAtMate,eq]
      exact Eval.call (n:=t) (m:=0) (b:=splitAtMate a xs) r (.ret _)

theorem split_size {A} [DecidableEq A] {a : A} {xs l r : List A}
    (h : splitAtMate a xs = some (l,r)) : xs.length = l.length + r.length + 1 := by
  induction xs generalizing l r with
  | nil => contradiction
  | cons b xs ih =>
    by_cases eq : b=a
    · simp [splitAtMate,eq] at h
      obtain ⟨rfl,rfl⟩ := h
      simp
    · cases e : splitAtMate a xs with
      | none => simp [splitAtMate,eq,e] at h
      | some pair =>
        obtain ⟨p,q⟩ := pair
        simp [splitAtMate,eq,e] at h
        obtain ⟨rfl,rfl⟩ := h
        have := ih e
        simp; omega

theorem caps_size {A} [DecidableEq A] {m : A → A} (fuel : Nat) (off : Nat)
    (xs : List A) {p : List Nat} (h : capPositions m fuel off xs = some p) : p.length ≤ xs.length := by
  induction fuel generalizing off xs p with
  | zero => cases xs with
    | nil => simp [capPositions] at h; simp [←h]
    | cons => contradiction
  | succ f ih =>
    cases xs with
    | nil => simp [capPositions] at h; simp [←h]
    | cons a xs =>
      cases e : splitAtMate (m a) xs with
      | none => simp [capPositions,e] at h
      | some pair =>
        obtain ⟨l,r⟩ := pair
        cases he : capPositions m f (off+1) l with
        | none => simp [capPositions,e,he] at h
        | some u =>
          cases hr : capPositions m f off r with
          | none => simp [capPositions,e,he,hr] at h
          | some v =>
            simp [capPositions,e,he,hr] at h
            subst p
            have := ih _ _ he
            have := ih _ _ hr
            have := split_size e
            simp; omega

def capP {A} [DecidableEq A] (mp : A → Proc A) :
    Nat → Nat → List A → Proc (Option (List Nat))
  | _,_,[] => .ret (some [])
  | 0,_,_::_ => .ret none
  | f+1,off,a::xs =>
      .call (fun _ => mp a) fun target =>
      .call (fun _ => splitP target xs) fun
        | none => .ret none
        | some (l,r) => .call (fun _ => capP mp f (off+1) l) fun
          | none => .ret none
          | some u => .call (fun _ => capP mp f off r) fun
            | none => .ret none
            | some v => .call (fun _ => appendP u (off::v)) (fun w => .ret (some w))

def capRound (M N : Nat) := M+4*N+10

theorem eval_caps {A} [DecidableEq A] {m : A → A} {mp : A → Proc A}
    (mate : ∀ a, ∃ t ≤ M, Eval (mp a) t (m a)) (fuel off : Nat) (xs : List A)
    (room : xs.length ≤ N) :
    ∃ t ≤ xs.length*capRound M N, Eval (capP mp fuel off xs) t (capPositions m fuel off xs) := by
  induction fuel generalizing off xs with
  | zero => cases xs <;> exact ⟨0,Nat.zero_le _,.ret _⟩
  | succ f ih =>
    cases xs with
    | nil => exact ⟨0,Nat.zero_le _,.ret _⟩
    | cons a xs =>
      obtain ⟨k,hk,em⟩ := mate a
      obtain ⟨s,hs,es⟩ := eval_split (m a) xs
      simp only [List.length_cons] at room ⊢
      cases hit : splitAtMate (m a) xs with
      | none =>
        rw [hit] at es
        refine ⟨k+(s+0+2)+2,?_,?_⟩
        · rw [Nat.succ_mul]; unfold capRound; omega
        · simp only [capP,capPositions,hit,Option.bind_none]
          apply Eval.call em
          exact Eval.call (n:=s) (m:=0) (b:=none) es (.ret _)
      | some pair =>
        obtain ⟨l,r⟩ := pair
        rw [hit] at es
        have size := split_size hit
        obtain ⟨c,hc,el⟩ := ih (off+1) l (by omega)
        have hsum : (xs.length+1)*capRound M N =
            l.length*capRound M N+r.length*capRound M N+2*capRound M N := by
          rw [size,Nat.add_mul,Nat.add_mul,Nat.add_mul]; omega
        cases left : capPositions m f (off+1) l with
        | none =>
          rw [left] at el
          refine ⟨k+(s+(c+0+2)+2)+2,?_,?_⟩
          · rw [hsum]; unfold capRound at *; omega
          · simp [capP,capPositions,hit,left,Option.some_bind,Option.bind_none]
            apply Eval.call em; apply Eval.call es
            exact Eval.call (n:=c) (m:=0) (b:=none) el (.ret _)
        | some u =>
          rw [left] at el
          obtain ⟨d,hd,er⟩ := ih off r (by omega)
          cases right : capPositions m f off r with
          | none =>
            rw [right] at er
            refine ⟨k+(s+(c+(d+0+2)+2)+2)+2,?_,?_⟩
            · rw [hsum]; unfold capRound at *; omega
            · simp [capP,capPositions,hit,left,right,Option.some_bind,Option.bind_none]
              apply Eval.call em; apply Eval.call es; apply Eval.call el
              exact Eval.call (n:=d) (m:=0) (b:=none) er (.ret _)
          | some v =>
            rw [right] at er
            have ulo := caps_size f (off+1) l left
            refine ⟨k+(s+(c+(d+(2*u.length+0+2)+2)+2)+2)+2,?_,?_⟩
            · rw [hsum]; unfold capRound at *; omega
            · simp [capP,capPositions,hit,left,right,Option.some_bind]
              apply Eval.call em; apply Eval.call es; apply Eval.call el; apply Eval.call er
              exact Eval.call (n:=2*u.length) (m:=0) (b:=u++off::v) (eval_append ..) (.ret _)

end DiceReduction.Plane.Machine
