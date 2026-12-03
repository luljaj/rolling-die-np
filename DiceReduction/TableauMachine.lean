import DiceReduction.CookMachine

namespace DiceReduction.Cook
open Plane.Machine (Proc Eval)

structure Builder (xs : List A) (time size : Nat) where
  code : Proc (List A)
  runs : Within code time xs
  bound : xs.length≤size

def Builder.done (xs : List A) (size : Nat) (known : xs.length≤size) : Builder xs 0 size :=
  ⟨.ret xs,Within.ret xs,known⟩

def catClock (a b s : Nat) := a+(b+2*s+2)+2

def Builder.cat (left : Builder xs a s) (right : Builder ys b t) :
    Builder (xs++ys) (catClock a b s) (s+t) where
  code := catP (fun _ => left.code) (fun _ => right.code)
  runs := (cat_within left.runs right.runs).mono (by have := left.bound; dsimp [catClock]; omega)
  bound := by simpa using Nat.add_le_add left.bound right.bound

def Builder.each (n : Nat) {f : Fin n → List A} (gens : ∀ i, Builder (f i) t s) :
    Builder ((List.finRange n).flatMap f) (loopClock n t s) (n*s) where
  code := eachP n (fun i => (gens i).code)
  runs := each_within _ _ _ _ _ (fun i => (gens i).runs) (fun i => (gens i).bound)
  bound := by
    have len (is : List (Fin n)) : (is.flatMap f).length≤is.length*s := by
      induction is with
      | nil => simp
      | cons i is ih =>
        simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
        have := (gens i).bound; omega
    simpa using len (List.finRange n)

def chosen (n : Nat) (name : Fin n → A) : Builder (choiceRow n name) (choiceClock n) (choiceSize n) :=
  ⟨choiceP n name,choice_within ..,by have := choice_bound n name; unfold volume at this; omega⟩

def rowClock (q a w : Nat) := catClock (catClock (choiceClock q) (choiceClock w) (choiceSize q))
  (loopClock w (choiceClock a) (choiceSize a)) (choiceSize q+choiceSize w)

def rowsBuilder (q a w t : Nat) : Builder (rowC q a w t) (rowClock q a w) (rowSize q a w) :=
  ((chosen q _).cat (chosen w _)).cat (Builder.each w (fun _ => chosen a _))

def stepClock (q a w : Nat) :=
  let branches := loopClock w (loopClock q (loopClock a (loopClock 2 0 3) (2*3)) (a*(2*3))) (q*(a*(2*3)))
  let keep := loopClock w (loopClock w (loopClock a 0 1) a) (w*a)
  catClock (catClock (choiceClock 2) branches (choiceSize 2)) keep (choiceSize 2+w*(q*(a*(2*3))))

def stepBuilder (M : Turing q a) (w t : Nat) :
    Builder (stepC M w t) (stepClock q a w) (choiceSize 2+w*(q*(a*(2*3)))+w*(w*a)) := by
  let effect (h : Fin w) (s : Fin q) (d : Fin a) (b : Fin 2) :=
    Builder.done (effectC M t h s d b) 3 (Nat.le_refl _)
  let other (h j : Fin w) (d : Fin a) := Builder.done (copyC q a t h j d) 1
    (by unfold copyC; split <;> simp [impliesVar])
  let ops := Builder.each w (fun h => Builder.each q (fun s =>
    Builder.each a (fun d => Builder.each 2 (effect h s d))))
  let copy := Builder.each w (fun h => Builder.each w (fun j => Builder.each a (other h j)))
  exact ((chosen 2 _).cat ops).cat (by simpa only [Nat.mul_one,every] using copy)

def readP (xs : List A) (i : Nat) : Proc (Option A) :=
  match xs,i with
  | [],_ => .ret none
  | x::_,0 => .ret (some x)
  | _::rest,j+1 => .tick (fun _ => readP rest j)

theorem read_within (xs : List A) (i : Nat) : Within (readP xs i) xs.length xs[i]? := by
  induction xs generalizing i with
  | nil => exact Within.ret none
  | cons x xs ih =>
    cases i with
    | zero => exact (Within.ret (some x)).mono (Nat.zero_le _)
    | succ j =>
      obtain ⟨t,ht,ex⟩ := ih j
      exact ⟨t+1,by simp; omega,.tick ex⟩

def initClock (n w : Nat) := catClock (catClock 0 0 1) (loopClock w (n+2) 1) 2

def initialBuilder (M : Turing q a) (x : List Bool) (w : Nat) :
    Builder (initialC M x w) (initClock x.length w) (2+w*1) := by
  let one (j : Fin w) : Builder (assertVar (Atom.tape (q:=q) 0 j.val ((M.start x).tape j))) (x.length+2) 1 :=
    ⟨.call (fun _ => readP x j) (fun b => .ret (assertVar (.tape 0 j ((b.map M.inputSymbol).getD M.blank)))),
      Within.call (p:=fun _ => readP x j) (k:=fun b => Proc.ret
        (assertVar (Atom.tape (q:=q) 0 j ((b.map M.inputSymbol).getD M.blank))))
        (read_within x j) (Within.ret _),Nat.le_refl _⟩
  exact ((Builder.done (assertVar (.state 0 M.initial : Atom q a)) 1 (Nat.le_refl 1)).cat
    (Builder.done (assertVar (.head 0 0 : Atom q a)) 1 (Nat.le_refl 1))).cat (Builder.each w one)

def acceptClock (q T : Nat) := loopClock (T+1) (loopClock q 0 1) q+2

def acceptingBuilder (M : Turing q a) (T : Nat) : Builder (acceptC M T) (acceptClock q T) 1 := by
  let flags (t : Fin (T+1)) (s : Fin q) : List (Lit (Atom q a)) :=
    if M.accept s then [trueLit (.state t s)] else []
  let flagCode (t : Fin (T+1)) (s : Fin q) := Builder.done (flags t s) 1 (by unfold flags; split <;> simp)
  let row (t : Fin (T+1)) : Builder ((List.finRange q).flatMap (flags t)) (loopClock q 0 1) q := by
    simpa using Builder.each q (flagCode t)
  let it := Builder.each (T+1) row
  have eq (t : Fin (T+1)) (ss : List (Fin q)) : ss.flatMap (flags t)=
      (ss.filter M.accept).map (fun s => trueLit (Atom.state t.val s)) := by
    induction ss with
    | nil => rfl
    | cons s ss ih => cases h : M.accept s <;> simp [flags,h,ih]
  refine ⟨.call (fun _ => it.code) (fun clause => .ret [clause]),?_,Nat.le_refl 1⟩
  have e := Within.call (p:=fun _ => it.code) (k:=fun clause => Proc.ret [clause]) it.runs (Within.ret _)
  simpa [eq,acceptC,acceptClock] using e

def tableClock (q a n T : Nat) :=
  let w := T+1
  let init := 2+w
  let rows := w*rowSize q a w
  let stepSize' := choiceSize 2+w*(q*(a*(2*3)))+w*(w*a)
  let steps := T*stepSize'
  catClock (catClock (catClock (initClock n w) (loopClock w (rowClock q a w) (rowSize q a w)) init)
    (loopClock T (stepClock q a w) stepSize') (init+rows)) (acceptClock q T) (init+rows+steps)

def tableBuilder (M : Turing q a) (x : List Bool) (T : Nat) :
    Builder (tableau M x T) (tableClock q a x.length T)
      (2+(T+1)+(T+1)*rowSize q a (T+1)+T*(choiceSize 2+(T+1)*(q*(a*(2*3)))+(T+1)*((T+1)*a))+1) := by
  let r := Builder.each (T+1) (fun i => rowsBuilder q a (T+1) i)
  let s := Builder.each T (fun i => stepBuilder M (T+1) i)
  have z := (((initialBuilder M x (T+1)).cat r).cat s).cat (acceptingBuilder M T)
  simpa only [Nat.mul_one,tableClock] using z

end DiceReduction.Cook
