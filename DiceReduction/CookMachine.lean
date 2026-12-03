import DiceReduction.TableauSize
import DiceReduction.PlaneMachine

namespace DiceReduction.Cook
open Plane.Machine (Proc Eval appendP eval_append)

/-- An upper bound on the number of procedure-machine transitions. Code
    and outputs are kept in the statement to tie each bound to its algorithm. -/
def Within (p : Proc A) (bound : Nat) (v : A) := ∃ t ≤ bound, Eval p t v

theorem Within.mono {p : Proc A} {b c : Nat} (h : Within p b v) (le : b≤c) : Within p c v := by
  obtain ⟨t,ht,e⟩ := h; exact ⟨t,Nat.le_trans ht le,e⟩

theorem Within.ret (v : A) : Within (.ret v) 0 v := ⟨0,Nat.le_refl _,.ret _⟩

theorem Within.call {p : Unit → Proc A} {k : A → Proc B}
    (h : Within (p ()) a x) (g : Within (k x) b y) : Within (.call p k) (a+b+2) y := by
  obtain ⟨n,hn,eh⟩ := h; obtain ⟨m,hm,eg⟩ := g
  exact ⟨_,by omega,Eval.call eh eg⟩

def flatP (f : A → Proc (List B)) : List A → Proc (List B)
  | [] => .ret []
  | x::xs => .call (fun _ => f x) fun head =>
    .call (fun _ => flatP f xs) fun tail => appendP head tail

theorem flat_within (p : A → Proc (List B)) (f : A → List B) (xs : List A) (cost size : Nat)
    (time : ∀ x ∈ xs, Within (p x) cost (f x)) (len : ∀ x ∈ xs, (f x).length≤size) :
    Within (flatP p xs) (xs.length*(cost+2*size+4)) (xs.flatMap f) := by
  induction xs with
  | nil => simpa [flatP] using (Within.ret ([] : List B))
  | cons x xs ih =>
    have h := time x (by simp)
    have l := len x (by simp)
    have rest := ih (fun a ha => time a (by simp [ha])) (fun a ha => len a (by simp [ha]))
    have append : Within (appendP (f x) (xs.flatMap f)) (2*(f x).length) _ :=
      ⟨_,Nat.le_refl _,eval_append ..⟩
    refine (Within.call (p:=fun _ => p x) (k:=fun hd =>
      Proc.call (fun _ => flatP p xs) fun tl => appendP hd tl) h (Within.call rest append)).mono ?_
    simp only [List.length_cons,Nat.succ_mul]; omega

def finBack (n : Nat) : (k : Nat) → k≤n → List (Fin n) → Proc (List (Fin n))
  | 0, _, out => .ret out
  | k+1, h, out => .tick (fun _ => finBack n k (by omega) (⟨k,h⟩::out))

private theorem fin_back (n k : Nat) (h : k≤n) (out : List (Fin n)) :
    Eval (finBack n k h out) k ((List.ofFn fun j : Fin k => (⟨j.val,by omega⟩ : Fin n))++out) := by
  induction k generalizing out with
  | zero => exact .ret _
  | succ k ih =>
    have eq : (List.ofFn fun j : Fin (k+1) => (⟨j.val,by omega⟩ : Fin n)) =
        (List.ofFn fun j : Fin k => (⟨j.val,by omega⟩ : Fin n))++[⟨k,h⟩] := by
      apply List.ext_getElem
      · simp
      · intro i _ bound
        by_cases hi : i<k
        · simp only [List.getElem_ofFn,List.getElem_append,List.length_ofFn,dif_pos hi]
        · have same : i=k := by simp at bound; omega
          subst i; simp only [List.getElem_ofFn,List.getElem_append,List.length_ofFn,
            Nat.lt_irrefl,dif_neg,↓reduceDIte,Nat.sub_self,List.getElem_cons_zero]
    rw [eq,List.append_assoc]
    exact .tick (ih (by omega) _)

def eachP (n : Nat) (p : Fin n → Proc (List A)) : Proc (List A) :=
  .call (fun _ => finBack n n (Nat.le_refl _) []) fun is => flatP p is

theorem each_within (n : Nat) (p : Fin n → Proc (List A)) (f : Fin n → List A) (cost size : Nat)
    (time : ∀ i, Within (p i) cost (f i)) (len : ∀ i, (f i).length≤size) :
    Within (eachP n p) (n+n*(cost+2*size+4)+2) ((List.finRange n).flatMap f) := by
  have gen : Within (finBack n n (Nat.le_refl _) []) n (List.finRange n) :=
    ⟨_,Nat.le_refl _,by simpa [List.finRange] using fin_back n n (Nat.le_refl _) []⟩
  exact Within.call gen (by simpa using flat_within _ _ (List.finRange n) _ _ (fun i _ => time i) (fun i _ => len i))

def catP (p q : Unit → Proc (List A)) : Proc (List A) :=
  .call p fun xs => .call q fun ys => appendP xs ys

theorem cat_within {p q : Unit → Proc (List A)} (h : Within (p ()) a xs) (k : Within (q ()) b ys) :
    Within (catP p q) (a+(b+2*xs.length+2)+2) (xs++ys) :=
  Within.call h (Within.call k ⟨_,Nat.le_refl _,eval_append ..⟩)

def loopClock (n cost size : Nat) := n+n*(cost+2*size+4)+2

/-- Compile one exact-one constraint. Every alternative and each
    pair of alternatives is inspected by the register machine. -/
def choiceP (n : Nat) (name : Fin n → A) : Proc (CNF A) :=
  .call (fun _ => eachP n (fun i => .ret [trueLit (name i)])) fun first =>
    .call (fun _ => eachP n (fun i => eachP n fun j =>
      .ret (if i=j then [] else [[falseLit (name i),falseLit (name j)]]))) fun rest =>
      .ret (first::rest)

def choiceClock (n : Nat) := loopClock n 0 1 + (loopClock n (loopClock n 0 1) n+2)+2

theorem choice_within (n : Nat) (name : Fin n → A) :
    Within (choiceP n name) (choiceClock n) (choiceRow n name) := by
  let pair := fun i j : Fin n => if i=j then ([] : CNF A) else [[falseLit (name i),falseLit (name j)]]
  have single (i j : Fin n) : (pair i j).length≤1 := by dsimp [pair]; split <;> simp
  have run (i : Fin n) := each_within n (fun j => Proc.ret (pair i j)) (pair i) 0 1
    (fun _ => Within.ret _) (single i)
  have size (i : Fin n) : ((List.finRange n).flatMap (pair i)).length≤n := by
    have h (xs : List (Fin n)) : (xs.flatMap (pair i)).length≤xs.length := by
      induction xs with
      | nil => exact Nat.le_refl 0
      | cons j xs ih => have := single i j; simp only [List.flatMap_cons,List.length_append,List.length_cons]; omega
    simpa using h (List.finRange n)
  have inner := each_within n _ _ (loopClock n 0 1) n run size
  have first := each_within n (fun i => Proc.ret [trueLit (name i)]) _ 0 1
    (fun _ => Within.ret _) (fun _ => Nat.le_refl 1)
  have one (xs : List (Fin n)) : xs.flatMap (fun i => [trueLit (name i)])=xs.map (fun i => trueLit (name i)) := by
    induction xs with
    | nil => rfl
    | cons i is ih => simp [ih]
  have hd := one (List.finRange n)
  rw [hd] at first
  have joined := Within.call (p:=fun _ => eachP n (fun i => Proc.ret [trueLit (name i)]))
    (k:=fun hd => Proc.call (fun _ => eachP n (fun i => eachP n fun j => Proc.ret (pair i j)))
      (fun tl => .ret (hd::tl))) first (Within.call inner (Within.ret _))
  simpa [choiceClock,loopClock,choiceP,choiceRow,every,pair] using joined

end DiceReduction.Cook
