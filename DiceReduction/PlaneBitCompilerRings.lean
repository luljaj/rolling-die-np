import DiceReduction.PlaneBitCompilerScan
import DiceReduction.ClockedBitRoutine

namespace DiceReduction.Plane.BitCompiler
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Graph

def encodePair (p : Nat × Nat) : Bits := unary p.1 ++ unary p.2

def pairRecords (ps : List (Nat × Nat)) : Bits :=
  ps.flatMap (fun p => true :: encodePair p)

/-- An explicit directed successor table precedes the unchanged disk records. -/
def tableScene (rows : List (List Nat)) (ds : List (Disk Key)) : Bits :=
  encodeList encodePair (rows.flatMap ringPairs) ++ encodeList encodeDisk ds

namespace RingMachine

private def bank (x first prev out : Bits) : Mem 5 :=
  fun i => if i = 0 then x else if i = 1 then first else if i = 2 then prev else if i = 3 then out else []

private theorem set0 (x f p o y : Bits) : mset (bank x f p o) 0 y = bank y f p o := by
  funext j; by_cases h : j = 0 <;> simp [mset,bank,h]
private theorem set1 (x f p o y : Bits) : mset (bank x f p o) 1 y = bank x y p o := by
  funext j; by_cases h : j = 1 <;> simp [mset,bank,h]
private theorem set2 (x f p o y : Bits) : mset (bank x f p o) 2 y = bank x f y o := by
  funext j; by_cases h : j = 2 <;> simp [mset,bank,h]
private theorem set3 (x f p o y : Bits) : mset (bank x f p o) 3 y = bank x f p y := by
  funext j; by_cases h : j = 3 <;> simp [mset,bank,h]

private abbrev word (a : Nat) := (unary a).reverse

private def pairStart : DRoutine 5 Unit := seq (push 3 true) (copyAll 2 3 4)

private theorem prefix_run (x f o : Bits) (v : Nat) :
    pairStart.Within (bank x f (word v) o) (7*(v+1)+5) ()
      (bank x f (word v) (word v ++ true::o)) := by
  have tag := within_push 3 true (bank x f (word v) o)
  change (push 3 true).Within _ _ () (mset (bank x f (word v) o) 3 (true::o)) at tag
  rw [set3] at tag
  have copy := within_copyAll (src := (2 : Fin 5)) (dst := 3) (tmp := 4) (by decide) (by decide)
    (by decide) (bank x f (word v) (true::o)) rfl
  change (copyAll _ _ _).Within _ (7*(word v).length+4) () (mset (bank x f (word v) (true::o)) 3 (word v ++ true::o)) at copy
  rw [set3,List.length_reverse,BoardBit.unary_length] at copy
  exact (tag.seq copy).mono (by omega)

private def rowFollow : Option Bool → DRoutine 5 (Option Unit)
  | some true => seq pairStart (seq (clearStack 2) (seq (Scanner.nat 0 2 (by decide)).code
      (seq (copyAll 2 3 4) (pure none))))
  | _ => seq pairStart (seq (copyAll 1 3 4) (seq (clearStack 1) (seq (clearStack 2) (pure (some ())))))

private def rowLoop := loop (bind (pop (0 : Fin 5)) rowFollow)

private theorem copy2 (x f p o : Bits) :
    (copyAll (2 : Fin 5) 3 4).Within (bank x f p o) (7*p.length+4) () (bank x f p (p++o)) := by
  have h := within_copyAll (src := (2 : Fin 5)) (dst := 3) (tmp := 4) (by decide) (by decide)
    (by decide) (bank x f p o) rfl
  change (copyAll _ _ _).Within _ (7*p.length+4) () (mset (bank x f p o) 3 (p++o)) at h
  simpa only [set3] using h

private theorem copy1 (x f p o : Bits) :
    (copyAll (1 : Fin 5) 3 4).Within (bank x f p o) (7*f.length+4) () (bank x f p (f++o)) := by
  have h := within_copyAll (src := (1 : Fin 5)) (dst := 3) (tmp := 4) (by decide) (by decide)
    (by decide) (bank x f p o) rfl
  change (copyAll _ _ _).Within _ (7*f.length+4) () (mset (bank x f p o) 3 (f++o)) at h
  simpa only [set3] using h

private theorem erase2 (x f p o : Bits) :
    (clearStack 2).Within (bank x f p o) (3*p.length+2) () (bank x f [] o) := by
  have h := within_clearStack 2 (bank x f p o)
  change (clearStack _).Within _ (3*p.length+2) () (mset (bank x f p o) 2 []) at h
  simpa only [set2] using h

private theorem erase1 (x f p o : Bits) :
    (clearStack 1).Within (bank x f p o) (3*f.length+2) () (bank x [] p o) := by
  have h := within_clearStack 1 (bank x f p o)
  change (clearStack _).Within _ (3*f.length+2) () (mset (bank x f p o) 1 []) at h
  simpa only [set1] using h

private theorem scan (a : Nat) (tail f o : Bits) :
    (Scanner.nat (0 : Fin 5) 2 (by decide)).code.Within (bank (unary a ++ tail) f [] o)
      (4*((unary a).length+1)) () (bank tail f (word a) o) := by
  have h := (Scanner.nat (0 : Fin 5) 2 (by decide)).run a tail (bank (unary a ++ tail) f [] o) rfl
  change (Scanner.nat (0 : Fin 5) 2 (by decide)).code.Within _ _ () (mset (mset (bank (unary a ++ tail) f [] o) 0 tail) 2 (word a ++ [])) at h
  simpa only [List.append_nil,set0,set2] using h

private theorem pop0 (b : Bool) (tail f p o : Bits) :
    (pop (0 : Fin 5)).Within (bank (b::tail) f p o) 1 (some b) (bank tail f p o) := by
  have h := within_pop_cons (m:=bank (b::tail) f p o) 0 rfl
  simpa only [set0] using h

private def chain (v f : Nat) (xs : List Nat) := (v::xs).zip (xs++[f])

private theorem row_run (f v : Nat) (xs : List Nat) (o tail : Bits) (N : Nat)
    (hf : f ≤ N) (hv : v ≤ N) (hx : ∀ a ∈ xs, a ≤ N) :
    rowLoop.Within (bank (encodeList unary xs ++ tail) (word f) (word v) o)
      ((xs.length+1)*(32*N+60)) ()
      (bank tail [] [] ((pairRecords (chain v f xs)).reverse ++ o)) := by
  induction xs generalizing v o with
  | nil =>
    have tag := pop0 false tail (word f) (word v) o
    have pref := prefix_run tail (word f) o v
    let o1 := word v ++ true::o
    let o2 := word f ++ o1
    have rest := (copy1 tail (word f) (word v) o1).seq
      ((erase1 tail (word f) (word v) o2).seq ((erase2 tail [] (word v) o2).seq (within_pure (some ()) _)))
    have st := Within.bind (f:=rowFollow) tag (pref.seq rest)
    have full := Within.loop_done st
    simpa [rowLoop,encodeList,chain,pairRecords,encodePair,o1,o2,word,List.append_assoc] using
      full.mono (show _ ≤ 32*N+60 by simp only [List.length_reverse,BoardBit.unary_length]; omega)
  | cons a xs ih =>
    let more := encodeList unary xs ++ tail
    let src := unary a ++ more
    have tag := pop0 true src (word f) (word v) o
    have pref := prefix_run src (word f) o v
    let o1 := word v ++ true::o
    let o2 := word a ++ o1
    have rest := (erase2 src (word f) (word v) o1).seq ((scan a more (word f) o1).seq
      ((copy2 more (word f) (word a) o1).seq (within_pure (none : Option Unit) _)))
    have step := Within.bind (f:=rowFollow) tag (pref.seq rest)
    have ha := hx a List.mem_cons_self
    have tailRun := ih a o2 ha (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    have full := Within.loop_more step tailRun
    simpa only [chain,List.zip_cons_cons,pairRecords,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      encodePair,encodeList,List.cons_append,List.reverse_append,List.reverse_cons,List.singleton_append,
      List.append_assoc,src,more,o1,o2] using full.mono (show _ ≤ ((a::xs).length+1)*(32*N+60) by
        simp only [List.length_cons,List.length_reverse,BoardBit.unary_length,Nat.succ_mul]; omega)

private def startRow : Option Bool → DRoutine 5 Unit
  | some true => seq (Scanner.nat 0 2 (by decide)).code (seq (copyAll 2 1 4) rowLoop)
  | _ => pure ()

private def row := bind (pop (0 : Fin 5)) startRow

private theorem start_run (xs : List Nat) (tail o : Bits) (N : Nat) (hs : ∀ a ∈ xs, a ≤ N) :
    row.Within (bank (encodeList unary xs ++ tail) [] [] o) ((xs.length+2)*(32*N+60)) ()
      (bank tail [] [] ((pairRecords (ringPairs xs)).reverse ++ o)) := by
  cases xs with
  | nil =>
    exact (Within.bind (f:=startRow) (pop0 false tail [] [] o) (within_pure () _)).mono
      (by simp; omega)
  | cons a xs =>
    let rest := encodeList unary xs ++ tail
    have one := pop0 true (unary a ++ rest) [] [] o
    have get := scan a rest [] o
    have dup := within_copyAll (src:=(2 : Fin 5)) (dst:=1) (tmp:=4) (by decide) (by decide)
      (by decide) (bank rest [] (word a) o) rfl
    change (copyAll _ _ _).Within _ (7*(word a).length+4) () (mset (bank rest [] (word a) o) 1 (word a ++ [])) at dup
    rw [List.append_nil,set1] at dup
    have ha := hs a List.mem_cons_self
    have later := row_run a a xs o tail N ha ha (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    have st := Within.bind (f:=startRow) one (get.seq (dup.seq later))
    simpa only [row,encodeList,List.cons_append,List.append_assoc,rest,chain,ringPairs] using
      st.mono (show _ ≤ ((a::xs).length+2)*(32*N+60) by
        simp only [List.length_cons,List.length_reverse,BoardBit.unary_length,Nat.succ_mul]; omega)

private def ringAction : Option Bool → DRoutine 5 (Option Unit)
  | some true => seq row (pure none)
  | _ => seq (push 3 false) (pure (some ()))

private def loopRings := loop (bind (pop (0 : Fin 5)) ringAction)

private theorem pairs_append (a b : List (Nat × Nat)) :
    pairRecords (a++b) = pairRecords a ++ pairRecords b := List.flatMap_append

private theorem pairs_encode (a : List (Nat × Nat)) :
    encodeList encodePair a = pairRecords a ++ [false] := by
  induction a with
  | nil => rfl
  | cons p a ih => simp [encodeList,pairRecords,List.append_assoc,ih]

private theorem cost_row (xs : List Nat) :
    xs.length+1 ≤ (encodeList unary xs).length := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons a xs ih => simp only [encodeList,List.length_cons,List.length_append]; omega

private theorem value_le (xs : List Nat) {a} (hx : a ∈ xs) :
    a ≤ (encodeList unary xs).length := by
  induction xs with
  | nil => cases hx
  | cons b xs ih =>
    simp only [encodeList,List.length_cons,List.length_append,BoardBit.unary_length]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h; omega

private theorem rings_run (rows : List (List Nat)) (tail o : Bits) (N : Nat)
    (hle : (encodeList (encodeList unary) rows).length ≤ N) :
    loopRings.Within (bank (encodeList (encodeList unary) rows ++ tail) [] [] o)
      (((encodeList (encodeList unary) rows).length+1)*(64*N+124)) ()
      (bank tail [] [] ((encodeList encodePair (rows.flatMap ringPairs)).reverse ++ o)) := by
  induction rows generalizing o with
  | nil =>
    have endBit := within_push 3 false (bank tail [] [] o)
    change (push 3 false).Within _ 1 () (mset (bank tail [] [] o) 3 (false::o)) at endBit
    rw [set3] at endBit
    exact (Within.loop_done (Within.bind (f:=ringAction) (pop0 false tail [] [] o)
      (endBit.seq (within_pure _ _)))).mono (by simp [encodeList]; omega)
  | cons xs rows ih =>
    let more := encodeList (encodeList unary) rows ++ tail
    let bits := encodeList unary xs
    have first := pop0 true (bits ++ more) [] [] o
    simp only [encodeList,List.length_cons,List.length_append] at hle
    have hrow := start_run xs more o N (fun z hz => Nat.le_trans (value_le xs hz) (by omega))
    have st := Within.bind (f:=ringAction) first (hrow.seq (within_pure (none : Option Unit) _))
    have rec := ih ((pairRecords (ringPairs xs)).reverse ++ o) (by omega)
    have full := Within.loop_more st rec
    have bound : 1+((xs.length+2)*(32*N+60)+1)+(((encodeList (encodeList unary) rows).length+1)*(64*N+124)) ≤
        ((encodeList (encodeList unary) (xs::rows)).length+1)*(64*N+124) := by
      simp only [encodeList,List.length_cons,List.length_append]
      dsimp [bits] at *
      have len := cost_row xs
      have ma := Nat.mul_le_mul_right (32*N+60) len
      have mb := Nat.mul_le_mul_left (encodeList unary xs).length (show 32*N+60 ≤ 64*N+124 by omega)
      simp only [Nat.succ_mul,Nat.add_mul] at *
      omega
    simpa only [loopRings, List.flatMap_cons, pairs_encode, pairs_append, encodeList,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_assoc,List.cons_append,bits,more]
      using full.mono bound

def program : DRoutine 5 Unit := seq (moveAll 4 0) (seq loopRings (moveAll 0 3))

def clock : Polynomial := .add (.add (.mul (.constant 6) .input) (.constant 4))
  (.mul (.add .input (.constant 1)) (.add (.mul (.constant 64) .input) (.constant 124)))

def lowerRings := program.clockedOutput 4 3 clock

def transduction : Complexity.Transduction lowerRings := program.clockedTransduction 4 3 clock

theorem lower_encode (rows : List (List Nat)) (ds : List (Disk Key)) :
    lowerRings (encodeScene rows ds) = tableScene rows ds := by
  let x := encodeScene rows ds
  let m := initMem (4 : Fin 5) x
  let tail := encodeList encodeDisk ds
  let N := x.length
  have init := within_moveAll (src := (4 : Fin 5)) (dst := 0) (by decide) m
  rw [show m 4 = x.reverse from rfl, show m 0 = [] from rfl,List.reverse_reverse,
    List.length_reverse,List.append_nil] at init
  have eqm : mset (mset m 4 []) 0 x = bank x [] [] [] := by
    funext j
    by_cases h : j = 0 <;> by_cases h4 : j = 4 <;> simp [m,mset,bank,initMem,h,h4]
  rw [eqm] at init
  have hN : N = (encodeList (encodeList unary) rows).length + tail.length :=
    List.length_append ..
  have scanRows := rings_run rows tail [] N (by omega)
  simp only [List.append_nil] at scanRows
  let table := encodeList encodePair (rows.flatMap ringPairs)
  have flush := within_moveAll (src:=(0 : Fin 5)) (dst:=3) (by decide) (bank tail [] [] table.reverse)
  change (moveAll _ _).Within _ (3*tail.length+2) () (mset (mset (bank tail [] [] table.reverse) 0 []) 3
    (tail.reverse ++ table.reverse)) at flush
  rw [set0,set3] at flush
  have full := init.seq (scanRows.seq flush)
  have big := Nat.mul_le_mul_right (64*N+124) (show (encodeList (encodeList unary) rows).length+1 ≤ N+1 by omega)
  have budget : 3*x.length+2+(((encodeList (encodeList unary) rows).length+1)*(64*N+124)+(3*tail.length+2))
      ≤ clock.eval x.length := by
    change 3*N+2+(_+(3*tail.length+2)) ≤ 6*N+4+(N+1)*(64*N+124)
    omega
  have eqout := program.clockedOutput_eq 4 3 clock (full.mono budget)
  change program.clockedOutput 4 3 clock x = (tail.reverse ++ table.reverse).reverse at eqout
  simpa only [lowerRings,x,tableScene,table,tail,List.reverse_append,List.reverse_reverse] using eqout

end RingMachine
end DiceReduction.Plane.BitCompiler
