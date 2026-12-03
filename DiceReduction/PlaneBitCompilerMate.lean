import DiceReduction.PlaneBitCompilerRings
import DiceReduction.PlaneBitCompilerOps

namespace DiceReduction.Plane.BitCompiler
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Words

/-- The first directed pair with the requested key, falling back to the key itself. -/
def neighbor (back : Bool) (q : Nat) : List (Nat × Nat) → Nat
  | [] => q
  | (a,b)::xs => if (if back then b else a) = q then (if back then a else b) else neighbor back q xs

theorem numericMate_neighbor (rows : List (List Nat)) (p : Key) :
    numericMate rows p = (!p.1,neighbor p.1 p.2 (rows.flatMap Graph.ringPairs)) := by
  rcases p with ⟨b,q⟩
  unfold numericMate
  generalize rows.flatMap Graph.ringPairs = table
  induction table with
  | nil => rfl
  | cons pair ps ih =>
    rcases pair with ⟨x,y⟩
    cases b <;> simp [List.find?_cons,neighbor] at ih ⊢ <;> split <;> simp_all

namespace MateMachine

private def bank (x q a b ans : Bits) : Mem 5 :=
  fun i => if i=0 then x else if i=1 then q else if i=2 then a else if i=3 then b else ans

@[local simp] private theorem get0 (x q a b ans : Bits) : bank x q a b ans 0=x := rfl
@[local simp] private theorem get1 (x q a b ans : Bits) : bank x q a b ans 1=q := rfl
@[local simp] private theorem get2 (x q a b ans : Bits) : bank x q a b ans 2=a := rfl
@[local simp] private theorem get3 (x q a b ans : Bits) : bank x q a b ans 3=b := rfl
@[local simp] private theorem get4 (x q a b ans : Bits) : bank x q a b ans 4=ans := rfl

@[local simp] private theorem set0 (x q a b o v : Bits) : mset (bank x q a b o) 0 v = bank v q a b o := by
  funext j; by_cases h : j=0 <;> simp [mset,bank,h]
@[local simp] private theorem set2 (x q a b o v : Bits) : mset (bank x q a b o) 2 v = bank x q v b o := by
  funext j; by_cases h : j=2 <;> simp [mset,bank,h]
@[local simp] private theorem set3 (x q a b o v : Bits) : mset (bank x q a b o) 3 v = bank x q a v o := by
  funext j; by_cases h : j=3 <;> simp [mset,bank,h]
@[local simp] private theorem set4 (x q a b o v : Bits) : mset (bank x q a b o) 4 v = bank x q a b v := by
  funext ⟨j,hj⟩; match j with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | _+5 => omega

private abbrev word (n : Nat) := (unary n).reverse

private def matchEnd (back : Bool) (hit : Bool) : Op 5 (Option Unit) :=
  let clear := (Op.clear 2).seq (Op.clear 3)
  if hit then
    let save := if back then Op.copy 2 4 (by decide) else Op.copy 3 4 (by decide)
    save.seq (clear.seq ((Op.clear 0).seq (Op.pure (some ()))))
  else clear.seq (Op.pure none)

private def fields (back : Bool) : Op 5 (Option Unit) :=
  let test := if back then Op.equalLen 3 1 (by decide) else Op.equalLen 2 1 (by decide)
  (Op.unaryTo 0 2 (by decide)).seq ((Op.unaryTo 0 3 (by decide)).seq (test.bind (matchEnd back)))

private def advanceTable (back : Bool) : Option Bool → Op 5 (Option Unit)
  | some true => fields back
  | _ => (Op.copy 1 4 (by decide)).seq (Op.pure (some ()))

private def one (back : Bool) : Op 5 (Option Unit) := (Op.getBit 0).bind (advanceTable back)

def lookup (back : Bool) := loop (one back).code

private theorem fields_spec (back : Bool) (a b q : Nat) (tail : Bits) (N : Nat)
    (hq : q ≤ N) (ha : a ≤ N) (hb : b ≤ N) (hl : tail.length ≤ N) :
    let m := bank (unary a ++ (unary b ++ tail)) (word q) [] [] []
    let found := (if back then b else a) = q
    let result := if found then some () else none
    let last := if found then bank [] (word q) [] [] (word (if back then a else b))
      else bank tail (word q) [] [] []
    (fields back).code.Within (view m) (60*N+100) result (view last) := by
  dsimp only
  let m := bank (unary a ++ (unary b ++ tail)) (word q) [] [] []
  have aok := Op.unary_run (0 : Fin 5) 2 (by decide) a (unary b ++ tail) m rfl
  let m1 := bank (unary b ++ tail) (word q) (word a) [] []
  have bok := Op.unary_run (0 : Fin 5) 3 (by decide) b tail m1 rfl
  simp only [advance,m,get2,set0,set2,List.append_nil] at aok
  simp only [advance,m1,get3,set0,set3,List.append_nil] at bok
  suffices spec : (fields back).pre m ∧
      (fields back).eval m =
        (if (if back then b else a) = q then some () else none,
         if (if back then b else a) = q then bank [] (word q) [] [] (word (if back then a else b))
          else bank tail (word q) [] [] []) ∧ (fields back).cost m ≤ 60*N+100 by
    have run := ((fields back).run m spec.1).mono spec.2.2
    rwa [spec.2.1] at run
  have la := BoardBit.unary_length a
  have lb := BoardBit.unary_length b
  cases back <;>
    simp only [fields,Op.seq,Op.bind,m,m1,aok.1,aok.2.1,aok.2.2,bok.1,bok.2.1,bok.2.2,
      Op.equalLen,matchEnd,Op.copy,Op.clear,Op.pure,word,BoardBit.unary_length,Bool.false_eq_true,↓reduceIte,
      get0,get1,get2,get3,get4,set0,set2,set3,set4,List.length_reverse] <;>
    by_cases hit : a=q <;> by_cases hit' : b=q <;>
    simp [hit,hit',Op.seq,Op.bind,Op.clear,Op.copy,Op.pure,BoardBit.unary_length] <;> omega

/-- Lookup consumes a disposable copy of the pair table and preserves the query.
Both scalar registers contain the reversed unary word, including its delimiter. -/
def ready (table : List (Nat × Nat)) (q : Nat) := view (bank (encodeList encodePair table) (word q) [] [] [])

def done (q result : Nat) := view (bank [] (word q) [] [] (word result))

theorem lookup_run (back : Bool) (table : List (Nat × Nat)) (q N : Nat)
    (hq : q ≤ N) (ht : (encodeList encodePair table).length ≤ N) :
    (lookup back).Within (ready table q) ((table.length+1)*(60*N+102)) () (done q (neighbor back q table)) := by
  induction table with
  | nil =>
    let m := bank [false] (word q) [] [] []
    have h := (one back).run m (by simp [one,Op.bind,Op.getBit,advanceTable,Op.seq,Op.copy,Op.pure,m])
    have run := Within.loop_done (show (one back).code.Within (view m) (1+(7*(q+1)+4+1)) (some ())
        (done q q) from by simpa [one,Op.bind,Op.getBit,advanceTable,Op.seq,Op.copy,Op.pure,m,done,word,
          BoardBit.unary_length] using h)
    exact run.mono (by simp; omega)
  | cons p table ih =>
    obtain ⟨a,b⟩ := p
    let tail := encodeList encodePair table
    let m := bank (true :: (unary a ++ (unary b ++ tail))) (word q) [] [] []
    let after := bank (unary a ++ (unary b ++ tail)) (word q) [] [] []
    have read := (Op.getBit (0 : Fin 5)).run m trivial
    simp only [Op.getBit,m,get0,List.head?_cons,List.tail_cons,set0] at read
    simp only [encodeList,encodePair,List.length_cons,List.length_append,BoardBit.unary_length] at ht
    have fieldsRun := fields_spec back a b q tail N hq (by omega) (by omega) (by dsimp [tail]; omega)
    by_cases eqv : (if back then b else a) = q
    · simp only [eqv,if_true] at fieldsRun
      have part := Within.bind (f:=fun b => (advanceTable back b).code) read fieldsRun
      have run := Within.loop_done part
      simpa [neighbor,eqv,lookup,ready,done,encodeList,encodePair,tail,List.append_assoc] using
        run.mono (show _ ≤ ((a,b)::table).length.succ*(60*N+102) by simp only [List.length_cons,Nat.succ_mul]; omega)
    · simp only [eqv,if_false] at fieldsRun
      have part := Within.bind (f:=fun b => (advanceTable back b).code) read fieldsRun
      have run := Within.loop_more part (ih (by omega))
      simpa [neighbor,eqv,lookup,ready,done,encodeList,encodePair,tail,List.append_assoc] using
        run.mono (show _ ≤ ((a,b)::table).length.succ*(60*N+102) by simp only [List.length_cons,Nat.succ_mul]; omega)

end MateMachine
end DiceReduction.Plane.BitCompiler
