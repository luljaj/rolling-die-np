import DiceReduction.FormulaLayoutBitPacked
import DiceReduction.FormulaLayoutBitWords
import DiceReduction.PlesnikIndexedRouting

namespace DiceReduction.FormulaLayoutBit
open Cook Cook.Bit Plesnik Plesnik.Layout Encoding Word
open Query (ones)

namespace Word

def dropW (p lim : Word n) := p.each
  (ltCase z lim.wk (.bits []) (.bits [false]))
  (ltCase z lim.wk (.bits []) (.bits [true]))

private theorem enumDrop (xs : Bits) (j lim : Nat) :
    enumerate j (fun i b => if i<lim then [] else [b]) xs=xs.drop (lim-j) := by
  induction xs generalizing j with
  | nil => simp [enumerate]
  | cons b xs ih =>
    by_cases h : j<lim
    · have eq : lim-j=(lim-(j+1))+1 := by omega
      simp [enumerate,h,eq,ih]
    · simp [enumerate,h,ih,show lim-j=0 by omega,show lim-(j+1)=0 by omega]

@[simp] theorem eval_dropW (p lim : Word n) (v : Args n) :
    (dropW p lim).eval v=(p.eval v).drop (lim.eval v).length := by
  simp only [dropW,eval,eval_ltCase,eval_wk]
  change enumerate 0 (fun i bit => if bit then (if (ones i).length<(lim.eval v).length then [] else [true])
    else (if (ones i).length<(lim.eval v).length then [] else [false])) _=_
  have h (i : Nat) (b : Bool) :
      (if b then (if i<(lim.eval v).length then [] else [true]) else
        (if i<(lim.eval v).length then [] else [false])) =
      if i<(lim.eval v).length then [] else [b] := by cases b <;> rfl
  simp only [List.length_replicate,h]
  simpa using enumDrop (p.eval v) 0 (lim.eval v).length

def plus (p q : Word n) := (size p).app (size q)
def minus (p q : Word n) := size (dropW p q)

private theorem plus_ones (a b : Nat) : ones a ++ ones b=ones (a+b) := by
  induction a with
  | zero => simp
  | succ a ih => simp only [Nat.succ_add,ones,List.replicate_succ,List.cons_append];rw [ih]

@[simp] theorem eval_plus (p q : Word n) (v : Args n) :
    (plus p q).eval v=ones ((p.eval v).length+(q.eval v).length) := by simp [plus,eval,plus_ones]
@[simp] theorem eval_minus (p q : Word n) (v : Args n) :
    (minus p q).eval v=ones ((p.eval v).length-(q.eval v).length) := by simp [minus]

def payload (p : Word n) := dropW p ((leading p).app (num 1))
private theorem leading_unary (n : Nat) (s : Bits) :
    ((unary n++s).takeWhile id).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => change ((true::(unary n++s)).takeWhile id).length=n+1
                 simpa only [List.takeWhile_cons,id_eq,if_true,List.length_cons] using congrArg (·+1) ih

@[simp] theorem eval_headNat {p : Word n} {v : Args n} {u : Nat} {s : Bits}
    (hp : p.eval v=unary u++s) : (leading p).eval v=ones u := by simp [hp,leading_unary]
@[simp] theorem eval_payload {p : Word n} {v : Args n} {u : Nat} {s : Bits}
    (hp : p.eval v=unary u++s) : (payload p).eval v=s := by
  simp only [payload,eval_dropW,hp,eval,eval_headNat hp,List.length_append,List.length_replicate]
  rw [← show (unary u).length=u+1 from by simp [unary]]
  exact List.drop_left

def groupOrder (keys bounds : Word n) : Word n :=
  range bounds (indexedFields keys.wk
    (Word.test (.arg 0) (.arg 2) (unaryWord (.arg 1)) (num 0)))

def groupNums (K : Nat) (xs : List Nat) : List Nat :=
  (List.range K).flatMap fun b => ((xs.zipIdx.filter fun z => z.1==b).map Prod.snd)

private theorem group_part (xs : List Nat) (start b : Nat) :
    enumerateNat start (fun i k => if k=b then unary i else []) xs =
      packList (((xs.zipIdx start).filter (fun p => p.1==b)).map Prod.snd) := by
  induction xs generalizing start with
  | nil => rfl
  | cons k xs ih =>
    by_cases eq : k=b <;> simp [enumerateNat,eq,ih,List.filter_cons,packList]

@[simp] theorem eval_groupOrder {p lim : Word n} {v : Args n} (xs : List Nat)
    (hp : p.eval v=packList xs) :
    (groupOrder p lim).eval v=packList (groupNums (lim.eval v).length xs) := by
  simp only [groupOrder,eval_range]
  unfold groupNums packList
  rw [List.flatMap_assoc]
  apply congrArg (fun f => (List.range (lim.eval v).length).flatMap f)
  funext b
  rw [eval_indexedFields _ xs (by simpa using hp)]
  change Word.enumerateNat 0 (fun i k => if (ones k).length=(ones b).length then
    (unaryWord (.arg 1)).eval (cons (ones k) (cons (ones i) (cons (ones b) v))) else []) xs=_
  have one (x y t : Bits) : cons x (cons y (cons t v)) 1 = y := rfl
  simpa only [eval_unary,eval,one,List.length_replicate] using group_part xs 0 b

end Word

def groupedBits (bs : Bits) : Bits :=
  let p : Word 1 := .arg 0
  (Word.groupOrder (Word.payload p) (Word.leading p)).eval (fun _ => packBits bs)

def groupedTransduction : Complexity.Transduction groupedBits :=
  packTransduction.seq ((Word.groupOrder (Word.payload (.arg (0:Fin 1))) (Word.leading (.arg 0))).transduction)

theorem groupedBits_encode (F : NumberedFormula) :
    groupedBits (encodeFormula F)=Word.packList (Word.groupNums (2*F.1) (keys F.2)) := by
  rcases F with ⟨n,F⟩
  have hp : (Word.arg (0:Fin 1)).eval (fun _ => packBits (encodeFormula ⟨n,F⟩))=
      unary (2*n)++Word.packList (keys F) := packBits_encode _
  have hh := Word.eval_headNat hp
  have ht := Word.eval_payload hp
  unfold groupedBits
  simp only [Word.eval_groupOrder _ ht,hh,List.length_replicate]

end DiceReduction.FormulaLayoutBit
