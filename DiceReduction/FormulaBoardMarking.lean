import DiceReduction.FormulaLayoutMachine

namespace DiceReduction.Plesnik.Layout
open Cook Encoding FormulaLayoutBit FormulaLayoutBit.Word FormulaLayoutBit.Machine

private def digitW (p : InitialFaces) (a : Word n) := ([1,2,3,4,5,6] : List Nat).foldr
  (fun k rest => a.test (num k) (.bits (unary (p.digit k))) rest) (.bits (unary 0))

private theorem eval_digitW (p : InitialFaces) (a : Word n) (v : Args n) :
    (digitW p a).eval v=unary (p.digit (val a v)) := by
  simp only [digitW,List.foldr_cons,List.foldr_nil,eval,List.length_replicate,val]
  generalize (a.eval v).length=i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | i+7 => simp [InitialFaces.digit]

private def markingW (p : InitialFaces) (src : Word n) := indexedFields src
  (ltCase (.arg 1) (num 2) (unaryWord z) (digitW p z))

def markingBits (p : InitialFaces) (x : Bits) := (markingW p (.arg 0 : Word 1)).eval (fun _ => x)

def markingTransduction (p : InitialFaces) : Complexity.Transduction (markingBits p) :=
  Word.transduction (markingW p (.arg 0))

theorem markingBits_input (p : InitialFaces) (std : p.standard) (b : Board) :
    markingBits p (input b)=input (p.board std b) := by
  let v : Args 1 := fun _ => input b
  have hv : (.arg 0 : Word 1).eval v=packList (b.height::b.width::b.digits) := by
    simp [v,eval,Encoding.input,packList,numbers,List.append_assoc]
  change (markingW p (.arg 0)).eval v=_
  rw [markingW,eval_indexedFields _ _ hv]
  have body (i a : Nat) :
      (ltCase (.arg 1) (num 2) (unaryWord z) (digitW p z)).eval (cons (Query.ones a) (cons (Query.ones i) v))=
        if i<2 then unary a else unary (p.digit a) := by
    have h : val (.arg (1 : Fin 3)) (cons (Query.ones a) (cons (Query.ones i) v))=i := List.length_replicate
    simp only [eval_lt',h,val_num,eval_unary,eval_z,List.length_replicate,eval_digitW,val_z]
  simp only [body]
  have tail (xs : List Nat) (i : Nat) (hi : 2≤i) :
      enumerateNat i (fun j a => if j<2 then unary a else unary (p.digit a)) xs=numbers (xs.map p.digit) := by
    induction xs generalizing i with
    | nil => rfl
    | cons x xs ih => simp [enumerateNat,show ¬i<2 by omega,ih (i+1) (by omega),numbers]
  simp [enumerateNat,tail _ 2 (by decide),input,InitialFaces.board,List.append_assoc]

end DiceReduction.Plesnik.Layout