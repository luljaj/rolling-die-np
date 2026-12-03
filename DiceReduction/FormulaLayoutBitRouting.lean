import DiceReduction.FormulaLayoutBitGroup

namespace DiceReduction.FormulaLayoutBit
open Cook Cook.Bit Plesnik Plesnik.Layout Encoding
open Query (ones)

def occurrenceId {F : Formula n} (o : Occurrence F) := 3*o.1.val+o.2.val

theorem occurrenceId_injective {F : Formula n} {u v : Occurrence F}
    (h : occurrenceId u=occurrenceId v) : u=v := by
  apply Prod.ext <;> apply Fin.ext <;> dsimp [occurrenceId] at h <;>
    have hu := u.2.isLt <;> have hv := v.2.isLt <;> omega

private theorem range3 (n start : Nat) :
    (List.finRange n).flatMap (fun j => [start+3*j.val,start+3*j.val+1,start+3*j.val+2]) =
      List.range' start (3*n) := by
  induction n generalizing start with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,Nat.mul_succ]
    simp only [List.range'_succ,List.cons_append,List.nil_append,Fin.val_zero,Nat.mul_zero,Nat.add_zero]
    have h := ih (start+3)
    simp only [Function.comp_def,Fin.val_succ,Nat.mul_succ] at *
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem occurrences_numbered (F : Formula n) :
    (occurrences F).map occurrenceId = List.range (3*F.length) := by
  simpa [occurrences,occurrenceId,List.map_flatMap,List.map_map,
    show List.finRange 3=[0,1,2] from rfl,Function.comp_def,List.range_eq_range'] using range3 F.length 0

def bucketKey (v : Fin n × Bool) := key v.1.val v.2

private theorem bucket_inj {a b : Fin n × Bool} (h : bucketKey a=bucketKey b) : a=b := by
  rcases a with ⟨a,sa⟩;rcases b with ⟨b,sb⟩
  cases sa <;> cases sb <;> simp [bucketKey,key] at h ⊢ <;> first | exact Fin.ext (by omega) | omega

private theorem bucket_range (n start : Nat) :
    (List.finRange n).flatMap (fun j => [start+2*j.val,start+2*j.val+1])=List.range' start (2*n) := by
  induction n generalizing start with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,Nat.mul_succ]
    simp only [List.range'_succ,List.cons_append,List.nil_append,Fin.val_zero,Nat.mul_zero,Nat.add_zero]
    have h := ih (start+2)
    simpa [Function.comp_def,Fin.val_succ,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem buckets_numbered (n : Nat) : (buckets n).map bucketKey=List.range (2*n) := by
  simpa [buckets,bucketKey,key,List.map_flatMap,List.range_eq_range'] using bucket_range n 0

private theorem zipId {A : Type} (xs : List A) (start : Nat) (f : A→Nat) (g : A→Nat)
    (hs : xs.map f=List.range' start xs.length) :
    (xs.map g).zipIdx start = xs.map (fun a => (g a,f a)) := by
  induction xs generalizing start with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at hs
    simp [hs.1,ih (start+1) hs.2]

theorem groupNums_eq (F : Formula n) :
    Word.groupNums (2*n) (keys F) = (grouped F).map occurrenceId := by
  let xs := occurrences F
  have len : xs.length=3*F.length := by simpa [xs] using congrArg List.length (occurrences_numbered F)
  have zip := zipId xs 0 occurrenceId (fun o => bucketKey (target F o))
    (by simpa [len,List.range_eq_range'] using occurrences_numbered F)
  change ((List.range (2*n)).flatMap (fun b => (((xs.map (fun o => bucketKey (target F o))).zipIdx.filter
    (fun z => z.1==b)).map Prod.snd)))=_
  rw [zip,← buckets_numbered,List.flatMap_map]
  simp only [grouped,List.map_flatMap]
  apply congrArg (fun f => (buckets n).flatMap f)
  funext b
  rw [List.filter_map]
  simp only [Function.comp_def,List.map_map]
  congr 1
  apply List.filter_congr
  intro o _
  by_cases eq : target F o=b <;> simp [eq,show bucketKey (target F o)=bucketKey b ↔ target F o=b
    from ⟨fun h => bucket_inj h,fun h => h ▸ rfl⟩]

theorem grouped_canonical (F : NumberedFormula) :
  groupedBits (encodeFormula F)=Word.packList ((grouped F.2).map occurrenceId) := by
  rw [groupedBits_encode,groupNums_eq]

namespace Word
@[local simp] private theorem argOne (v : Args n) (x i : Bits) : (Word.arg (1 : Fin (n+2))).eval (cons x (cons i v)) = i := rfl
@[local simp] private theorem numEval (v : Args n) (i : Nat) : (num i).eval v = ones i := rfl

def natRange (p : Word n) := range p (unaryWord z)
@[simp] theorem eval_natRange (p : Word n) (v : Args n) :
    (natRange p).eval v=packList (List.range (p.eval v).length) := by simp [natRange,packList]

private theorem enum_zip (xs : List Nat) (k : Nat) (f : Nat→Nat→Bits) :
    enumerateNat k f xs=(xs.zipIdx k).flatMap (fun z => f z.2 z.1) := by
  induction xs generalizing k <;> simp [enumerateNat, *]

def takeFields (p lim : Word n) := indexedFields p (ltCase (.arg 1) lim.wk.wk (unaryWord z) (num 0))

@[simp] theorem eval_takeFields {p : Word n} (lim : Word n) (v : Args n) (xs : List Nat) (h : p.eval v=packList xs) :
    (takeFields p lim).eval v=packList (xs.take (lim.eval v).length) := by
  rw [takeFields,eval_indexedFields _ xs h]
  let k := (lim.eval v).length
  have eq (xs : List Nat) (i : Nat) :
      enumerateNat i (fun j x => if j<k then unary x else []) xs=packList (xs.take (k-i)) := by
    induction xs generalizing i with
    | nil => simp [enumerateNat,packList]
    | cons x xs ih =>
      by_cases hi : i<k
      · simp [enumerateNat,hi,ih,show k-i=(k-(i+1))+1 by omega,packList]
      · simp [enumerateNat,hi,ih,show k-i=0 by omega,show k-(i+1)=0 by omega,packList]
  have harg (x i : Nat) : (Word.arg (1:Fin (n+2))).eval (cons (ones x) (cons (ones i) v))=ones i := rfl
  simpa only [eval_ltCase,eval_unary,eval_z,harg,eval_wk,List.length_replicate,Nat.sub_zero] using eq xs 0

def hits (p needle : Word n) := fields p (.test z needle.wk (num 1) (num 0))
private theorem any_mem (xs : List Nat) (k : Nat) :
    (xs.flatMap (fun i => if i=k then [true] else [])).length=0 ↔ k∉xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : a=k
    · subst a;simp
    · simpa only [List.flatMap_cons,if_neg h,List.nil_append,List.mem_cons,not_or,
        Ne.symm h,not_false_eq_true,true_and] using ih
theorem hits_empty {p : Word n} (needle : Word n) (v : Args n) (xs : List Nat) (hp : p.eval v=packList xs) :
    ((hits p needle).eval v).length=0 ↔ (needle.eval v).length∉xs := by
  rw [hits,eval_fields _ xs hp]
  have h (x : Nat) : (Word.z : Word (n+1)).eval (cons (ones x) v)=ones x := rfl
  simpa only [eval_wk,eval,h,cons,Fin.cases_zero,List.length_replicate,ones,List.replicate_succ,List.replicate_zero] using any_mem xs (needle.eval v).length

def without (p seen : Word n) := fields p (iteW (hits seen.wk z) (num 0) (unaryWord z))

theorem eval_without {p seen : Word n} (v : Args n) (xs ys : List Nat)
    (hx : p.eval v=packList xs) (hy : seen.eval v=packList ys) :
    (without p seen).eval v=packList (remaining xs ys) := by
  rw [without,eval_fields _ xs hx]
  have h (x : Nat) := hits_empty (p:=seen.wk) z (cons (ones x) v) ys (by simpa using hy)
  simp only [eval_z,List.length_replicate] at h
  suffices eq : ∀ x : Nat, (iteW (hits seen.wk z) (num 0) (unaryWord z)).eval (cons (ones x) v) =
      if x∈ys then [] else unary x by
    simp only [eq,remaining,packList]
    clear hx
    induction xs with
    | nil => rfl
    | cons x xs ih => by_cases hm : x∈ys <;> simp [hm,ih]
  intro x
  by_cases hm : x∈ys
  · have h' := fun he => (h x).mp he hm
    have ne : (hits seen.wk z).eval (cons (ones x) v) ≠ [] := fun e => h' (by rw [e];rfl)
    simp [iteW,eval,hm,ne]
  · have h' := (h x).mpr hm
    simp [iteW,eval,hm,h',cons]

def indexOf (p needle : Word n) := leading (fields p (.test z needle.wk (.bits [false]) (.bits [true])))

theorem eval_indexOf {p : Word n} (needle : Word n) (v : Args n) (xs : List Nat) (hp : p.eval v=packList xs) :
    (indexOf p needle).eval v=ones (xs.idxOf (needle.eval v).length) := by
  rw [indexOf,eval_leading,eval_fields _ xs hp]
  let k := (needle.eval v).length
  have h (x : Nat) : ((Word.test z needle.wk (.bits [false]) (.bits [true])).eval (cons (ones x) v)) =
      if x=k then [false] else [true] := by simp [eval,k,cons]
  simp only [h]
  apply congrArg ones
  clear hp h
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases eq : a=k
    · subst a;simp [k,List.takeWhile]
    · simp [eq,k,List.idxOf_cons,beq_eq_false_iff_ne.mpr eq,List.takeWhile] at *
      exact ih

def descending (offset distance : Word n) :=
  range distance (unaryWord (plus offset.wk (minus (minus distance.wk (num 1)) z)))

theorem eval_descending (a d : Word n) (v : Args n) :
    (descending a d).eval v=packList (swapIndices (a.eval v).length (d.eval v).length) := by
  simp only [descending,eval_range,eval_unary,eval_plus,eval_minus,eval_z,eval_wk,List.length_replicate]
  let k := (d.eval v).length
  have rev : (List.range k).reverse=(List.range k).map (fun j => k-1-j) := by
    apply List.ext_getElem <;> simp
  change _ = packList (swapIndices (a.eval v).length k)
  rw [swapIndices,rev]
  simp [packList,List.flatMap_map,Function.comp_def,k]

def swaps (xs ys : Word n) : Word n :=
  indexedFields ys (descending (.arg 1)
    (indexOf (without xs.wk.wk (takeFields ys.wk.wk (.arg 1))) z))

theorem eval_swaps {p q : Word n} (v : Args n) (xs ys : List Nat)
    (hp : p.eval v=packList xs) (hq : q.eval v=packList ys) :
    (swaps p q).eval v=packList (indexedSwaps xs ys) := by
  rw [swaps,eval_indexedFields _ ys hq,enum_zip]
  have row (i x : Nat) := eval_without (cons (ones x) (cons (ones i) v)) xs (ys.take i)
    (p:=p.wk.wk) (seen:=takeFields q.wk.wk (.arg 1)) (by simpa using hp)
    (by simpa using eval_takeFields (.arg 1) (cons (ones x) (cons (ones i) v)) ys
          (p:=q.wk.wk) (by simpa using hq))
  simp only [eval_descending,eval_indexOf _ _ _ (row _ _),eval_z,List.length_replicate]
  unfold indexedSwaps packList
  rw [List.flatMap_assoc]
  have he : ys.zipIdx = (List.finRange ys.length).map (fun i => (ys.get i,i.val)) := by
    apply List.ext_getElem <;> simp
  rw [he,List.flatMap_map]
  simp [Function.comp_def]
def countFields (p : Word n) := fields p (num 1)

theorem eval_countFields {p : Word n} (v : Args n) (xs : List Nat) (hp : p.eval v=packList xs) :
    (countFields p).eval v = ones xs.length := by
  rw [countFields,eval_fields _ xs hp]
  clear hp
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa only [List.flatMap_cons,List.length_cons,ones,List.replicate_succ,List.cons_append,
      List.nil_append] using congrArg (true :: ·) ih

end Word

private theorem mappedIndex [DecidableEq A] [DecidableEq B] (f : A→B) (hf : ∀ {a b}, f a=f b → a=b)
    (xs : List A) (x : A) : (xs.map f).idxOf (f x)=xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases eq : a=x
    · subst a;simp
    · have ne : f a≠f x := fun h=>eq (hf h)
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr ne,beq_eq_false_iff_ne.mpr eq,ih]

private theorem mappedErase [DecidableEq A] [DecidableEq B] (f : A→B) (hf : ∀ {a b}, f a=f b → a=b)
    (xs : List A) (x : A) : (xs.map f).erase (f x)=(xs.erase x).map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases eq : a=x
    · subst a;simp
    · have ne : f a≠f x := fun h=>eq (hf h)
      simp [List.erase_cons,beq_eq_false_iff_ne.mpr ne,beq_eq_false_iff_ne.mpr eq,ih]

theorem mappedReorder [DecidableEq A] [DecidableEq B] (f : A→B) (hf : ∀ {a b}, f a=f b → a=b)
    (xs ys : List A) : reorder (xs.map f) (ys.map f)=reorder xs ys := by
  induction ys generalizing xs with
  | nil => rfl
  | cons y ys ih => simp [reorder,mappedIndex f hf,mappedErase f hf,ih]

def scheduleWord (order : Word n) := Word.swaps (Word.natRange (Word.countFields order)) order

def scheduleBits (bs : Bits) := (scheduleWord (.arg (0:Fin 1))).eval (fun _ => groupedBits bs)

def scheduleTransduction : Complexity.Transduction scheduleBits :=
  groupedTransduction.seq (scheduleWord (.arg (0:Fin 1))).transduction

theorem eval_scheduleWord {p : Word m} (v : Word.Args m) (F : Formula n)
    (hp : p.eval v=Word.packList ((grouped F).map occurrenceId)) :
    (scheduleWord p).eval v=Word.packList (schedule F) := by
  have len := (grouped_perm F).length_eq
  have occ := occurrences_numbered F
  have size := congrArg List.length occ
  have eq : List.range ((grouped F).map occurrenceId).length = (occurrences F).map occurrenceId := by
    rw [occ,List.length_map,len];congr 1;simpa only [List.length_map,List.length_range] using size
  have hn : (Word.natRange (Word.countFields p)).eval v=Word.packList ((occurrences F).map occurrenceId) := by
    simp only [Word.eval_natRange,Word.eval_countFields _ _ hp,List.length_replicate,eq]
  rw [scheduleWord,Word.eval_swaps _ _ _ hn hp,indexedSwaps_eq,mappedReorder occurrenceId occurrenceId_injective]
  · rfl
  · rw [occ];exact List.nodup_range

theorem scheduleBits_encode (F : NumberedFormula) :
    scheduleBits (encodeFormula F)=Word.packList (schedule F.2) :=
  eval_scheduleWord _ _ (grouped_canonical F)
end DiceReduction.FormulaLayoutBit
