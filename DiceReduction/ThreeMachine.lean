import DiceReduction.TableauMachine

namespace DiceReduction.Cook
open Plane.Machine (Proc Eval appendP eval_append lenP eval_len)

def shortP (row : Nat) : Nat → List (Lit A) → Proc (List (Triple (AuxVar A)))
  | i, [] => .ret (chain row i [])
  | i, l::ls => .call (fun _ => shortP row (i+1) ls) fun rest =>
    let here := flag row i
    let next := flag row (i+1)
    .ret (triple (neg here) (old l) next :: triple here (neg (old l)) (neg (old l)) ::
      triple here (neg next) (neg next) :: rest)

theorem short_run (row i : Nat) (ls : List (Lit A)) :
    Within (shortP row i ls) (2*ls.length) (chain row i ls) := by
  induction ls generalizing i with
  | nil => exact Within.ret _
  | cons l ls ih =>
    obtain ⟨t,bnd,rec⟩ := ih (i+1)
    refine ⟨t+0+2,by simp; omega,?_⟩
    unfold shortP
    apply Eval.call (p:=fun _ => shortP row (i+1) ls) (n:=t) (m:=0) rec
    exact .ret _

def shortRows (j : Nat) : CNF A → Proc (List (Triple (AuxVar A)))
  | [] => .ret []
  | c::cs => .call (fun _ => shortP j 0 c) fun chain =>
    .call (fun _ => shortRows (j+1) cs) fun tail =>
      appendP (triple (flag j 0) (flag j 0) (flag j 0)::chain) tail

theorem short_rows_run (j : Nat) (F : CNF A) :
    Within (shortRows j F) (8*volume F) (toTriplesAux j F) := by
  induction F generalizing j with
  | nil => exact Within.ret _
  | cons c cs ih =>
    obtain ⟨t,ht,rec⟩ := ih (j+1)
    obtain ⟨s,hs,gen⟩ := short_run j 0 c
    have r := Eval.call (p:=fun _ => shortP j 0 c)
      (f:=fun chain => Proc.call (fun _ => shortRows (j+1) cs) (fun tail =>
        appendP (triple (flag j 0) (flag j 0) (flag j 0)::chain) tail))
      gen (Eval.call rec (eval_append ..))
    exact ⟨_,by simp only [List.length_cons,chain_length,volume_cons]; omega,r⟩

def namesP (cs : List (Triple A)) := flatP (fun c => Proc.ret [(c 0).1,(c 1).1,(c 2).1]) cs

theorem names_run (cs : List (Triple A)) : Within (namesP cs) (cs.length*10) (names cs) := by
  exact flat_within _ (fun c : Triple A => (List.ofFn c).map Prod.fst) cs 0 3
    (fun c _ => Within.ret _) (fun _ _ => Nat.le_refl _)

def findIndexP [DecidableEq A] (key : A) : List A → Nat → Proc Nat
  | [], n => .ret n
  | x::xs, n => if x=key then .ret n else .tick (fun _ => findIndexP key xs (n+1))

theorem find_index_run [DecidableEq A] (key : A) (xs : List A) (n : Nat) :
    Within (findIndexP key xs n) xs.length (n+xs.idxOf key) := by
  induction xs generalizing n with
  | nil => exact Within.ret _
  | cons x xs ih =>
    by_cases eq : x=key
    · simp [eq,findIndexP]
      exact (Within.ret _).mono (Nat.zero_le _)
    · obtain ⟨t,ht,rec⟩ := ih (n+1)
      refine ⟨t+1,by simp; omega,?_⟩
      simpa [findIndexP,eq,List.idxOf_cons,beq_eq_false_iff_ne.mpr eq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using (Eval.tick (p:=fun _ => findIndexP key xs (n+1)) rec)

/-- The register k holds the runtime length of the key list. The bounds
    proof is erased. For each literal the actual first-index scan is counted. -/
def literalP [DecidableEq A] (keys : List A) (k : Nat) (l : Lit A) : Proc (Plesnik.Literal (k+1)) :=
  .call (fun _ => findIndexP l.1 keys 0) fun i => .ret (⟨min i k,by omega⟩,l.2)

theorem literal_run [DecidableEq A] (keys : List A) (l : Lit A) :
    Within (literalP keys keys.length l) (keys.length+2) (withSign (nameIndex keys) l) := by
  have bound := (nameIndex keys l.1).isLt
  change keys.idxOf l.1<keys.length+1 at bound
  obtain ⟨t,ht,exec⟩ := find_index_run l.1 keys 0
  refine ⟨t+0+2,by omega,Eval.call (p:=fun _ => findIndexP l.1 keys 0) exec ?_⟩
  simpa [Nat.min_eq_left (by omega : keys.idxOf l.1≤keys.length),withSign,nameIndex] using
    (Eval.ret (withSign (nameIndex keys) l))

def namedP [DecidableEq A] (keys : List A) (k : Nat) (c : Triple A) : Proc (Plesnik.Clause (k+1)) :=
  .call (fun _ => literalP keys k (c 0)) fun a =>
  .call (fun _ => literalP keys k (c 1)) fun b =>
  .call (fun _ => literalP keys k (c 2)) fun e => .ret (triple a b e)

theorem triple_eta (c : Triple A) : triple (c 0) (c 1) (c 2)=c := by
  funext i; obtain ⟨i,h⟩ := i; match i with
  | 0 | 1 | 2 => rfl
  | _+3 => omega

theorem named_run [DecidableEq A] (keys : List A) (c : Triple A) :
    Within (namedP keys keys.length c) (3*keys.length+12) (fun i => withSign (nameIndex keys) (c i)) := by
  obtain ⟨n,hn,a⟩ := literal_run keys (c 0)
  obtain ⟨m,hm,b⟩ := literal_run keys (c 1)
  obtain ⟨s,hs,e⟩ := literal_run keys (c 2)
  let f := fun i => withSign (nameIndex keys) (c i)
  have ret : Eval (Proc.ret (triple (f 0) (f 1) (f 2))) 0 f := triple_eta f ▸ Eval.ret f
  exact ⟨_,by omega,Eval.call (p:=fun _ => literalP keys keys.length (c 0)) a
    (Eval.call (p:=fun _ => literalP keys keys.length (c 1)) b
    (Eval.call (p:=fun _ => literalP keys keys.length (c 2)) e ret))⟩

def namedRows [DecidableEq A] (keys : List A) (k : Nat) : List (Triple A) → Proc (Plesnik.Formula (k+1))
  | [] => .ret []
  | c::cs => .call (fun _ => namedP keys k c) fun head =>
    .call (fun _ => namedRows keys k cs) fun tail => .ret (head::tail)

theorem named_rows_run [DecidableEq A] (keys : List A) (cs : List (Triple A)) :
    Within (namedRows keys keys.length cs) (cs.length*(3*keys.length+16))
      (cs.map fun c i => withSign (nameIndex keys) (c i)) := by
  induction cs with
  | nil => simpa [namedRows] using Within.ret ([] : Plesnik.Formula (keys.length+1))
  | cons c cs ih =>
    obtain ⟨s,bnd,emit⟩ := named_run keys c
    obtain ⟨t,ht,rest⟩ := ih
    exact ⟨s+(t+0+2)+2,by rw [List.length_cons,Nat.succ_mul]; omega,
      Eval.call (p:=fun _ => namedP keys keys.length c) emit
        (Eval.call (p:=fun _ => namedRows keys keys.length cs) rest (.ret _))⟩

abbrev NumberedFormula := (n : Nat) × Plesnik.Formula n

def threeP [DecidableEq A] (F : CNF A) : Proc NumberedFormula :=
  .call (fun _ => shortRows 0 F) fun cs =>
  .call (fun _ => namesP cs) fun keys =>
  .call (fun _ => lenP keys 0) fun k =>
  .call (fun _ => namedRows keys k cs) fun out => .ret ⟨k+1,out⟩

def threeClock (vol : Nat) := 8*vol+(3*vol)*10+9*vol+(3*vol)*(3*(9*vol)+16)+8

theorem three_run [DecidableEq A] (F : CNF A) :
    Within (threeP F) (threeClock (volume F)) ⟨_,sat3 F⟩ := by
  let cs := toTriplesAux 0 F
  let keys := names cs
  obtain ⟨t,ht,one⟩ := short_rows_run 0 F
  obtain ⟨s,hs,two⟩ := names_run cs
  have len : Eval (lenP keys 0) keys.length keys.length := by simpa using eval_len keys 0
  obtain ⟨m,hm,g⟩ := named_rows_run keys cs
  have count : cs.length≤3*volume F := by dsimp [cs]; rw [triples_length]; unfold volume; omega
  have keylen : keys.length≤9*volume F := by dsimp [keys]; rw [names_length]; omega
  have bound := Nat.mul_le_mul count (Nat.add_le_add_right (Nat.mul_le_mul_left 3 keylen) 16)
  refine ⟨t+(s+(keys.length+(m+0+2)+2)+2)+2,by dsimp only [threeClock]; omega,?_⟩
  exact Eval.call (p:=fun _ => shortRows 0 F) one (Eval.call (p:=fun _ => namesP cs) two
    (Eval.call (p:=fun _ => lenP keys 0) len (Eval.call (p:=fun _ => namedRows keys keys.length cs)
      (f:=fun out => Proc.ret (⟨keys.length+1,out⟩ : NumberedFormula)) g (.ret _))))

end DiceReduction.Cook
