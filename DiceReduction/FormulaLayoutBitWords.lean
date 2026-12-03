import DiceReduction.FormulaLayoutBitExpressions
import DiceReduction.Encoding

namespace DiceReduction.FormulaLayoutBit.Word
open Cook.Complexity (Bits)
open Encoding (unary)
open Query (ones)

@[local simp] private theorem cons_zero (x : Bits) (v : Args n) : cons x v 0=x := rfl

abbrev num (i : Nat) : Word n := .bits (ones i)
abbrev endBit : Word n := .bits [false]
def range (p : Word n) (body : Word (n+1)) := p.each body body
def size (p : Word n) := range p (num 1)
def unaryWord (p : Word n) := (size p).app endBit
def truth (p : Prop) [Decidable p] : Bits := if p then [true] else []
def iteW (c yes no : Word n) := c.test (num 0) no yes
def ltW (a b : Word n) := range b (Word.test z a.wk (num 1) (num 0))
def ltCase (a b yes no : Word n) := iteW (ltW a b) yes no

private theorem enumRange (xs : Bits) (i : Nat) (f : Nat→Bits) :
    enumerate i (fun j _ => f j) xs = (List.range' i xs.length).flatMap f := by
  induction xs generalizing i with
  | nil => rfl
  | cons b xs ih => simp [enumerate,List.range'_succ,ih]

@[simp] theorem eval_range (p : Word n) (body : Word (n+1)) (v : Args n) :
    (range p body).eval v=(List.range (p.eval v).length).flatMap (fun i => body.eval (cons (ones i) v)) := by
  simp [range,eval,enumRange,List.range_eq_range']

private theorem copies (xs : List A) : (xs.flatMap fun _ => [true])=ones xs.length := by
  induction xs <;> simp_all [ones,List.replicate_succ]
@[simp] theorem eval_size (p : Word n) (v : Args n) : (size p).eval v=ones (p.eval v).length := by
  simp [size,eval,copies]
@[simp] theorem eval_unary (p : Word n) (v : Args n) : (unaryWord p).eval v=unary (p.eval v).length := by
  simp [unaryWord,eval,unary]

private theorem member (xs : List Nat) (hd : xs.Nodup) (a : Nat) :
    (xs.flatMap fun i => if i=a then [true] else [])=truth (a∈xs) := by
  induction xs with
  | nil => simp [truth]
  | cons b bs ih =>
    have h := List.nodup_cons.mp hd
    by_cases eq : b=a
    · subst b;simp [ih h.2,truth,h.1]
    · simp [eq,Ne.symm eq,ih h.2,truth]

@[simp] theorem eval_lt (a b : Word n) (v : Args n) : (ltW a b).eval v = truth ((a.eval v).length<(b.eval v).length) := by
  simp only [ltW,eval_range,eval,eval_z,cons_zero,List.length_replicate,eval_wk]
  change (List.flatMap (fun i => if i=(a.eval v).length then [true] else []) _) = _
  simpa using member (List.range (b.eval v).length) List.nodup_range (a.eval v).length

@[simp] theorem eval_ltCase (a b yes no : Word n) (v : Args n) :
    (ltCase a b yes no).eval v = if (a.eval v).length<(b.eval v).length then yes.eval v else no.eval v := by
  by_cases h : (a.eval v).length<(b.eval v).length <;> simp [ltCase,iteW,eval,truth,h]

def takeW (p lim : Word n) := p.each
  (ltCase z lim.wk (.bits [false]) (.bits []))
  (ltCase z lim.wk (.bits [true]) (.bits []))

private theorem enumTake (xs : Bits) (j lim : Nat) :
    enumerate j (fun i b => if i<lim then [b] else []) xs=xs.take (lim-j) := by
  induction xs generalizing j with
  | nil => simp [enumerate]
  | cons b xs ih =>
    by_cases h : j<lim
    · have eq : lim-j=(lim-(j+1))+1 := by omega
      simp [enumerate,h,eq,ih]
    · simp [enumerate,h,ih,show lim-j=0 by omega,show lim-(j+1)=0 by omega]

@[simp] theorem eval_takeW (p lim : Word n) (v : Args n) :
    (takeW p lim).eval v=(p.eval v).take (lim.eval v).length := by
  simp only [takeW,eval,eval_ltCase,eval_z,cons_zero,List.length_replicate,eval_wk]
  have h (i : Nat) (b : Bool) :
      (if b then (if i<(lim.eval v).length then [true] else []) else
        (if i<(lim.eval v).length then [false] else [])) =
      if i<(lim.eval v).length then [b] else [] := by cases b <;> rfl
  simpa only [h,Nat.sub_zero] using enumTake (p.eval v) 0 (lim.eval v).length

def zeros (p : Word n) := p.each (num 1) (num 0)
private theorem enumZeros (xs : Bits) (i : Nat) :
    enumerate i (fun _ b => if b then [] else [true]) xs = ones (xs.count false) := by
  induction xs generalizing i with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [enumerate,ih,List.count_cons,List.replicate_succ]
@[simp] theorem eval_zeros (p : Word n) (v : Args n) : (zeros p).eval v=ones ((p.eval v).count false) :=
  enumZeros .. 

def leading (p : Word n) := p.each (num 0)
  ((zeros (takeW p.wk z)).test (num 0) (num 1) (num 0))

private theorem leading_aux (xs pre : Bits) :
    enumerate pre.length (fun i b => if b then
      (if (((pre++xs).take i).count false)=0 then [true] else []) else []) xs =
      (if pre.count false=0 then ones (xs.takeWhile id).length else []) := by
  induction xs generalizing pre with
  | nil => simp [enumerate]
  | cons b xs ih =>
    have h := ih (pre++[b])
    simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at h
    simp only [enumerate,h,List.take_left',List.count_append,List.count_singleton]
    cases b <;> by_cases hp : pre.count false=0 <;> simp [hp,List.replicate_succ,List.takeWhile] at *

@[simp] theorem eval_leading (p : Word n) (v : Args n) :
    (leading p).eval v=ones (((p.eval v).takeWhile id).length) := by
  simp only [leading,eval,eval_zeros,eval_takeW,eval_wk,eval_z,cons_zero,List.length_replicate]
  simpa only [List.nil_append,List.count_nil,List.length_nil,if_true] using leading_aux (p.eval v) []

/-- Loop over the completed unary fields in a word. Field values are exposed
    in unary to the body. Arbitrary input has a total finite meaning. -/
def fields (p : Word n) (body : Word (n+1)) := p.each
  (.local (leading (.rev (takeW p.wk z))) (body.renamed (Fin.cases 0 (Fin.succ ∘ Fin.succ))))
  (.bits [])

def packList (xs : List Nat) : Bits := xs.flatMap unary

private theorem readLeading (n : Nat) (pre : Bits) (hp : pre=[] ∨ pre.head?=some false) :
    ((ones n ++ pre).takeWhile id).length=n := by
  induction n with
  | zero =>
    cases pre with
    | nil => rfl
    | cons b pre => simp at hp;subst b;rfl
  | succ n ih =>
    change ((true::(ones n++pre)).takeWhile id).length=n+1
    simpa only [List.takeWhile_cons, id_eq, if_true, List.length_cons] using congrArg (·+1) ih

private theorem enumFields (xs : List Nat) (pre : Bits) (hp : pre=[] ∨ pre.getLast?=some false)
    (f : Nat→Bits) :
    enumerate pre.length (fun i b => if b then [] else
      f ((((pre++packList xs).take i).reverse.takeWhile id).length)) (packList xs) = xs.flatMap f := by
  induction xs generalizing pre with
  | nil => rfl
  | cons a xs ih =>
    let s := packList xs
    let flat := pre++unary a++s
    let funB := fun (i : Nat) (b : Bool) => if b then ([]:Bits) else f (((flat.take i).reverse.takeWhile id).length)
    have skip (n j : Nat) : enumerate j funB (ones n++false::s) =
        funB (j+n) false ++ enumerate (j+n+1) funB s := by
      induction n generalizing j with
      | zero => simp [enumerate]
      | succ n ih => simpa [ones,List.replicate_succ,enumerate,funB,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (j+1)
    have head : funB (pre.length+a) false = f a := by
      have eq : flat.take (pre.length+a)=pre++ones a := by
        have hlen : (pre++ones a).length=pre.length+a := by simp
        rw [← hlen]; have e : flat=(pre++ones a)++(false::s) := by simp [flat,unary,List.append_assoc]
        rw [e]; exact List.take_left
      simp only [funB, Bool.false_eq_true,if_false,eq,List.reverse_append,List.reverse_replicate]
      apply congrArg f;apply readLeading
      rcases hp with rfl|hp
      · simp
      · simp [hp]
    have tail := ih (pre++unary a) (Or.inr (by simp [unary,List.append_assoc]))
    have hp2 : (pre++unary a).length=pre.length+a+1 := by simp [unary];omega
    have eq : packList (a::xs)=ones a++false::s := by simp [packList,s,unary,List.append_assoc]
    have eq2 : pre++packList (a::xs)=flat := by simp [flat,packList,s,List.append_assoc]
    rw [eq2,eq];change enumerate pre.length funB (ones a++false::s)=f a++xs.flatMap f
    rw [skip,head]
    apply congrArg (f a ++ ·)
    simpa only [flat,funB,hp2] using tail

@[simp] theorem eval_fields {p : Word n} {v : Args n} (body : Word (n+1)) (xs : List Nat)
    (hs : p.eval v=packList xs) :
    (fields p body).eval v=xs.flatMap (fun x => body.eval (cons (ones x) v)) := by
  simp only [fields,eval,eval_leading,eval_takeW,eval_z,cons_zero,eval_wk,List.length_replicate,eval_renamed,hs]
  have eq (a b : Bits) : cons a (cons b v) ∘ Fin.cases 0 (Fin.succ ∘ Fin.succ)=cons a v := by
    funext i;exact Fin.cases rfl (fun _ => rfl) i
  simp only [eq]
  simpa only [List.nil_append,List.length_nil] using
    enumFields xs [] (Or.inl rfl) (fun x => body.eval (cons (ones x) v))

def enumerateNat (start : Nat) (f : Nat→Nat→Bits) : List Nat → Bits
  | [] => []
  | v::vs => f start v ++ enumerateNat (start+1) f vs

/-- Bind the unary value at index zero and its zero-based field ordinal at index one. -/
def indexedFields (p : Word n) (body : Word (n+2)) := p.each
  (.local (zeros (takeW p.wk z)) (.local
    (leading (.rev (takeW p.wk.wk z.wk)))
    (body.renamed (Fin.cases 0 (Fin.cases 1 (Fin.succ ∘ Fin.succ ∘ Fin.succ))))))
  (.bits [])

@[simp] private theorem ones_false (n : Nat) : (ones n).count false=0 := by
  induction n <;> simp_all [ones,List.replicate_succ,List.count_cons]

private theorem enumIndex (xs : List Nat) (pre : Bits) (hp : pre=[] ∨ pre.getLast?=some false)
    (f : Nat→Nat→Bits) :
    enumerate pre.length (fun i b => if b then [] else
      f (((pre++packList xs).take i).count false) ((((pre++packList xs).take i).reverse.takeWhile id).length))
      (packList xs) = enumerateNat (pre.count false) f xs := by
  induction xs generalizing pre with
  | nil => rfl
  | cons a xs ih =>
    let s := packList xs
    let flat := pre++unary a++s
    let funB := fun (i : Nat) (b : Bool) => if b then ([]:Bits) else
      f ((flat.take i).count false) (((flat.take i).reverse.takeWhile id).length)
    have skip (n j : Nat) : enumerate j funB (ones n++false::s) =
        funB (j+n) false ++ enumerate (j+n+1) funB s := by
      induction n generalizing j with
      | zero => simp [enumerate]
      | succ n ih => simpa [ones,List.replicate_succ,enumerate,funB,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (j+1)
    have head : funB (pre.length+a) false = f (pre.count false) a := by
      have eq : flat.take (pre.length+a)=pre++ones a := by
        have hlen : (pre++ones a).length=pre.length+a := by simp
        rw [← hlen]; have e : flat=(pre++ones a)++(false::s) := by simp [flat,unary,List.append_assoc]
        rw [e];exact List.take_left
      simp only [funB,Bool.false_eq_true,if_false,eq,List.reverse_append,List.reverse_replicate,List.count_append]
      have no : (ones a).count false=0 := by simp
      rw [no,Nat.add_zero];apply congrArg;apply readLeading
      rcases hp with rfl|hp
      · simp
      · simp [hp]
    have tail := ih (pre++unary a) (Or.inr (by simp [unary,List.append_assoc]))
    have hp2 : (pre++unary a).length=pre.length+a+1 := by simp [unary];omega
    have hp3 : (pre++unary a).count false=pre.count false+1 := by simp [List.count_append,unary,ones_false]
    have eq : packList (a::xs)=ones a++false::s := by simp [packList,s,unary,List.append_assoc]
    have eq2 : pre++packList (a::xs)=flat := by simp [flat,packList,s,List.append_assoc]
    rw [eq2,eq];change enumerate pre.length funB (ones a++false::s)=f _ a++enumerateNat _ f xs
    rw [skip,head];apply congrArg
    simpa only [flat,funB,hp2,hp3] using tail

@[simp] theorem eval_indexedFields {p : Word n} {v : Args n} (body : Word (n+2)) (xs : List Nat)
    (hs : p.eval v=packList xs) :
    (indexedFields p body).eval v=enumerateNat 0 (fun i x => body.eval (cons (ones x) (cons (ones i) v))) xs := by
  simp only [indexedFields,eval,eval_leading,eval_zeros,eval_takeW,eval_z,cons_zero,eval_wk,List.length_replicate,
    eval_renamed,hs]
  have eq (a b c : Bits) : cons a (cons b (cons c v)) ∘ Fin.cases 0
      (Fin.cases 1 (Fin.succ ∘ Fin.succ ∘ Fin.succ))=cons a (cons b v) := by
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    exact Fin.cases rfl (fun _ => rfl) i
  simp only [eq]
  simpa only [List.nil_append,List.length_nil,List.count_nil] using
    enumIndex xs [] (Or.inl rfl) (fun i x => body.eval (cons (ones x) (cons (ones i) v)))

/-- Out-of-range field lookup returns zero. -/
def nth (p i : Word n) : Word n :=
  indexedFields p (.test (.arg 1) i.wk.wk z (num 0))

private theorem enum_nth (xs : List Nat) (j k : Nat) (le : j≤k) :
    enumerateNat j (fun i a => if i=k then ones a else []) xs=ones (xs[k-j]?.getD 0) := by
  induction xs generalizing j with
  | nil => rfl
  | cons a xs ih =>
    by_cases e : j=k
    · subst k
      have skip (ys : List Nat) (i : Nat) (hi : j<i) :
          enumerateNat i (fun i a => if i=j then ones a else []) ys=[] := by
        induction ys generalizing i with
        | nil => rfl
        | cons b ys ih => simp [enumerateNat,show i≠j by omega,ih (i+1) (by omega)]
      simp [enumerateNat,skip xs (j+1) (by omega)]
    · have h : k-j=(k-(j+1))+1 := by omega
      simp [enumerateNat,e,h,ih (j+1) (by omega)]

theorem eval_nth {p : Word n} (i : Word n) (v : Args n) (xs : List Nat) (hs : p.eval v=packList xs) :
    (nth p i).eval v=ones (xs[(i.eval v).length]?.getD 0) := by
  rw [nth,eval_indexedFields _ xs hs]
  change enumerateNat 0 (fun j a => if (ones j).length=((i.wk.wk).eval (cons (ones a) (cons (ones j) v))).length
    then ones a else []) xs = _
  simp only [eval_wk,List.length_replicate]
  simpa using enum_nth xs 0 (i.eval v).length (Nat.zero_le _)

end DiceReduction.FormulaLayoutBit.Word
