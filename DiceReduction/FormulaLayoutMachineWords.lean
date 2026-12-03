import DiceReduction.FormulaLayoutMachineScan
import DiceReduction.FormulaLayoutBitWords
import DiceReduction.FormulaLayoutNumeric

namespace DiceReduction.FormulaLayoutBit.Machine
open Word Query Encoding

abbrev val (p : Word n) (v : Args n) := (p.eval v).length

@[simp] theorem val_num (i : Nat) (v : Args n) : val (num i) v=i := by simp [val,eval]
@[simp] theorem val_app (a b : Word n) (v : Args n) : val (a.app b) v=val a v+val b v := by simp [val,eval]
@[simp] theorem val_wk (a : Word n) (x : Bits) (v : Args n) : val a.wk (cons x v)=val a v := by simp [val]
@[simp] theorem val_z (i : Nat) (v : Args n) : val z (cons (ones i) v)=i := by simp [val]
@[simp] theorem val_test (a b yes no : Word n) (v : Args n) :
    val (.test a b yes no) v=if val a v=val b v then val yes v else val no v := by
  simp only [val,eval];split <;> rfl
@[simp] theorem val_ltCase (a b yes no : Word n) (v : Args n) :
    val (ltCase a b yes no) v=if val a v<val b v then val yes v else val no v := by
  simp only [val,eval_ltCase];split <;> rfl

def repeatW (i : Nat) (p : Word n) : Word n := match i with
  | 0 => num 0
  | i+1 => (repeatW i p).app p

@[simp] theorem val_repeatW (i : Nat) (p : Word n) (v : Args n) : val (repeatW i p) v=i*val p v := by
  induction i <;> simp [repeatW, *,Nat.succ_mul]

def times (a b : Word n) := range a b.wk
@[simp] theorem val_times (a b : Word n) (v : Args n) : val (times a b) v=val a v*val b v := by
  have h (ls : List Nat) : (ls.map fun _ => val b v).sum=ls.length * val b v := by
    induction ls <;> simp [ *,Nat.succ_mul,Nat.add_comm]
  simpa [val,times,List.length_flatMap] using h (List.range (val a v))

def minusW (a b : Word n) := range a (ltCase z b.wk (num 0) (num 1))

private theorem countFrom (n k : Nat) :
    ((List.range n).flatMap fun i => if i<k then ([] : Bits) else [true]).length=n-k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.flatMap_append,List.length_append,ih];by_cases h : n<k <;> simp [h] <;> omega

@[simp] theorem val_minusW (a b : Word n) (v : Args n) : val (minusW a b) v=val a v-val b v := by
  simpa [val,minusW,eval,cons] using countFrom (val a v) (val b v)

def divW (a : Word n) (d : Nat) := range a (ltCase a.wk (repeatW d (z.app (num 1))) (num 0) (num 1))

private theorem countDiv (n a d : Nat) (hd : 0<d) :
    ((List.range n).flatMap fun i => if a<d*(i+1) then ([] : Bits) else [true]).length=min n (a/d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    by_cases h : a<d*(n+1)
    · have hn : a/d<n+1 := (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [Nat.mul_comm] using h)
      simp [h,Nat.min_eq_right (by omega : a/d≤n),Nat.min_eq_right (by omega : a/d≤n+1)]
    · have hn : n+1≤a/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm];omega)
      simp [h,Nat.min_eq_left (by omega : n≤a/d),Nat.min_eq_left hn]

@[simp] theorem val_divW (a : Word n) (d : Nat) (hd : 0<d) (v : Args n) : val (divW a d) v=val a v/d := by
  have h := countDiv (val a v) (val a v) d hd
  rw [Nat.min_eq_right (Nat.div_le_self ..)] at h
  change ((range a _).eval v).length=_
  rw [eval_range]
  have hv (i : Nat) : val (repeatW d (z.app (num 1))) (cons (ones i) v)=d*(i+1) := by simp
  simpa only [eval_ltCase,eval_wk,hv,eval] using h

def modW (a : Word n) (d : Nat) := minusW a (repeatW d (divW a d))

@[simp] theorem val_modW (a : Word n) (d : Nat) (hd : 0<d) (v : Args n) :
    val (modW a d) v=val a v%d := by
  simp only [modW,val_minusW,val_repeatW,val_divW _ _ hd]
  have := Nat.mod_add_div (val a v) d
  omega

def writeList (xs : List A) (f : A → Word n) : Word n := xs.foldr (fun x t => (f x).app t) (num 0)

@[simp] theorem eval_writeList (xs : List A) (f : A → Word n) (v : Args n) :
    (writeList xs f).eval v=xs.flatMap fun x => (f x).eval v := by
  induction xs <;> simp_all [writeList,eval]

def entry (src ix : Word n) := Word.nth src ix

theorem val_entry (src ix : Word n) (v : Args n) (ns : List Nat) (hv : src.eval v=packList ns) :
    val (entry src ix) v=ns[val ix v]?.getD 0 := by
  simp [entry,val,Word.eval_nth _ _ _ hv]

def hubField (src k : Word n) (q : Nat) := entry src (((num 4).app (repeatW 10 k)).app (num q))

private theorem inBlock {hs : List HubRecord} {k : Nat} (hk : k<hs.length) (q : Nat) (hq : q<10) :
    (hs.flatMap hubFields)[10*k+q]?=(hubFields hs[k])[q]? := by
  induction hs generalizing k with
  | nil => simp at hk
  | cons h hs ih =>
    cases k with
    | zero => simpa [List.getElem?_append,hubFields_length,hq]
    | succ k =>
      have hlt : k<hs.length := by simpa using hk
      have e : 10*(k+1)+q-10=10*k+q := by omega
      simp [List.getElem?_append,hubFields_length,show ¬10*(k+1)+q<10 by omega,e,ih hlt]

theorem val_hubField (src k : Word n) (q : Nat) (v : Args n) (hs : List HubRecord)
    (hv : src.eval v=packList (fields m r count hs)) (hk : val k v<hs.length) (hq : q<10) :
    val (hubField src k q) v=(hubFields hs[val k v])[q]?.getD 0 := by
  rw [hubField,val_entry _ _ _ _ hv]
  simp only [val_app,val_num,val_repeatW,fields,List.getElem?_append,List.length_cons,List.length_nil]
  have h : ¬4+10*val k v+q<4 := by omega
  simp [h,show 4+10*val k v+q-4=10*val k v+q by omega,inBlock hk q hq]

theorem val_header (src : Word n) (v : Args n) (hs : List HubRecord)
    (hv : src.eval v=packList (fields m r count hs)) (i : Fin 4) :
    val (entry src (num i)) v=([hs.length,m,r,count]:List Nat)[i.val] := by
  rw [val_entry _ _ _ _ hv,val_num]
  rcases i with ⟨i,h⟩
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | i+4 => omega

end DiceReduction.FormulaLayoutBit.Machine