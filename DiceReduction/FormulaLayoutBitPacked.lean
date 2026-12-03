import DiceReduction.FormulaLayoutBit
import DiceReduction.BitStreamMachine

namespace DiceReduction.FormulaLayoutBit
open Cook Cook.Bit Plesnik Plesnik.Layout Encoding
open Cook.Tape.Stacks (Listed)

inductive Field | header | mark | number (pos : Fin 3) | sign (pos : Fin 3) | stop deriving DecidableEq
instance : Listed Field := ⟨⟨[.header,.mark,.number 0,.number 1,.number 2,.sign 0,.sign 1,.sign 2,.stop],
  fun f => by cases f <;> simp <;> rename_i i <;> revert i <;> decide⟩⟩

private def afterSign (pos : Fin 3) : Field := if pos=2 then .mark else .number (pos+1)
def literalStream : BitStream Field where
  next f b := match f with
    | .header => if b then .header else .mark
    | .mark => if b then .number 0 else .stop
    | .number i => if b then .number i else .sign i
    | .sign i => afterSign i
    | .stop => .stop
  emit f b := match f with
    | .header => if b then [true,true] else [false]
    | .number _ => if b then [true,true] else []
    | .sign _ => if b then [false] else [true,false]
    | _ => []
  bound := 2
  bounded f b := by cases f <;> cases b <;> simp

/-- The ordering key lists a variable's positive occurrences first. -/
def key (v : Nat) (sg : Bool) : Nat := 2*v+(if sg then 0 else 1)
def keys (F : Formula n) := (occurrences F).map (fun o => key (target F o).1.val (target F o).2)
def packed (F : Formula n) : Bits := unary (2*n) ++ (keys F).flatMap unary
def packBits (x : Bits) := literalStream.write .header x

def packTransduction : Complexity.Transduction packBits := by
  have t := literalStream.transduction Field.header [] [] false
  have eq : literalStream.output Field.header [] [] false = packBits := funext fun x => by simp [BitStream.output,packBits]
  exact eq ▸ t

private theorem unary_field (f g : Field) (n : Nat) (x : Bits)
    (one : literalStream.next f true=f) (zero : literalStream.next f false=g)
    (written : literalStream.emit f true=[true,true]) :
    literalStream.write f (unary n ++ x) =
      List.replicate (2*n) true ++ literalStream.emit f false ++ literalStream.write g x := by
  induction n with
  | zero => simp [unary,BitStream.write,zero]
  | succ n ih =>
    simp only [unary,List.replicate_succ,List.cons_append,BitStream.write,one,written] at ih ⊢
    rw [ih,Nat.mul_succ]
    simp [List.replicate_succ,List.append_assoc]

private theorem literal_write {n : Nat} (l : Lit (Fin n)) (pos : Fin 3) (x : Bits) :
    literalStream.write (.number pos) (encodeLit l ++ x) =
      unary (key l.1.val l.2) ++ literalStream.write (afterSign pos) x := by
  simp only [encodeLit,List.append_assoc,List.singleton_append]
  rw [unary_field (.number pos) (.sign pos) _ _ rfl rfl rfl]
  cases l with | mk i b =>
    cases b <;> simp [key,unary,BitStream.write,literalStream,List.append_assoc,List.replicate_succ]
    have shift (n : Nat) (tail : Bits) : List.replicate n true ++ true::tail = true::(List.replicate n true ++ tail) := by
      induction n <;> simp_all [List.replicate_succ]
    apply shift

private theorem triple_keys (F : Formula n) :
    keys F=F.flatMap (fun c => [key (c 0).1.val (c 0).2,key (c 1).1.val (c 1).2,key (c 2).1.val (c 2).2]) := by
  simp only [keys,occurrences,target,List.map_flatMap,List.map_map,Function.comp_def]
  have eq : List.finRange 3=[0,1,2] := rfl
  induction F with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons,List.finRange_succ,List.flatMap_cons,List.flatMap_map,List.getElem_cons_zero,
      List.getElem_cons_succ,Fin.val_zero,Fin.val_succ,Function.comp_def] at *
    simpa [eq] using congrArg (([key (c 0).1.val (c 0).2,key (c 1).1.val (c 1).2,key (c 2).1.val (c 2).2]) ++ ·) ih

theorem packBits_encode (F : NumberedFormula) : packBits (encodeFormula F)=packed F.2 := by
  rcases F with ⟨n,F⟩
  unfold packBits packed encodeFormula
  dsimp only
  rw [List.append_assoc,unary_field .header .mark n _ rfl rfl rfl,triple_keys]
  suffices h : literalStream.write .mark (encodeTriples F++[false]) =
      (F.flatMap fun c => [key (c 0).1.val (c 0).2,key (c 1).1.val (c 1).2,key (c 2).1.val (c 2).2]).flatMap unary by
    rw [h]; simp [unary,literalStream,List.append_assoc]
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [encodeTriples_cons,List.cons_append,List.append_assoc,BitStream.write]
    change literalStream.write (.number 0) (encodeTriple c ++ _) = _
    simp only [encodeTriple,List.append_assoc,literal_write,
      show afterSign 0 = .number 1 from rfl, show afterSign 1 = .number 2 from rfl,
      show afterSign 2 = .mark from rfl]
    change _ ++ (_ ++ (_ ++ literalStream.write .mark (encodeTriples F++[false]))) = _
    rw [ih]
    simp [List.flatMap_append,List.append_assoc]

end DiceReduction.FormulaLayoutBit
