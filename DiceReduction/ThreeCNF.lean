import Std

namespace DiceReduction.Cook

abbrev Lit (A : Type) := A × Bool
abbrev CNF (A : Type) := List (List (Lit A))
abbrev Triple (A : Type) := Fin 3 → Lit A

def satLit (v : A → Bool) (l : Lit A) : Prop := v l.1=l.2
def satClause (v : A → Bool) (c : List (Lit A)) : Prop := ∃ l ∈ c, satLit v l
def models (v : A → Bool) (F : CNF A) : Prop := ∀ c ∈ F, satClause v c
def models3 (v : A → Bool) (F : List (Triple A)) : Prop := ∀ c ∈ F, ∃ i, satLit v (c i)

theorem models3_cons (v : A → Bool) (c : Triple A) (cs : List (Triple A)) :
    models3 v (c::cs) ↔ (∃ i, satLit v (c i)) ∧ models3 v cs := by simp [models3]
theorem models3_app (v : A → Bool) (a b : List (Triple A)) :
    models3 v (a++b) ↔ models3 v a ∧ models3 v b := by simp [models3,List.mem_append,or_imp,forall_and]

def triple (a b c : Lit A) : Triple A := fun i => match i.val with
  | 0 => a | 1 => b | _ => c

theorem triple_sat (v : A → Bool) (a b c : Lit A) :
    (∃ i, satLit v (triple a b c i)) ↔ satLit v a ∨ satLit v b ∨ satLit v c := by
  constructor
  · rintro ⟨⟨i,h⟩,hi⟩
    match i with
    | 0 => exact Or.inl hi
    | 1 => exact Or.inr (Or.inl hi)
    | _+2 => exact Or.inr (Or.inr hi)
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

def withSign (f : A → B) (l : Lit A) : Lit B := (f l.1,l.2)
def neg (l : Lit A) : Lit A := (l.1,!l.2)

abbrev AuxVar (A : Type) := Sum A (Nat × Nat)
def old (l : Lit A) : Lit (AuxVar A) := withSign .inl l
def flag (row col : Nat) : Lit (AuxVar A) := (.inr (row,col),true)

/-- The flag at a literal equals the disjunction of that literal and the
    next flag. A false terminal flag handles the empty clause as well. -/
def chain (row : Nat) : Nat → List (Lit A) → List (Triple (AuxVar A))
  | i, [] => let z := neg (flag row i); [triple z z z]
  | i, l::ls =>
    let here := flag row i
    let next := flag row (i+1)
    triple (neg here) (old l) next :: triple here (neg (old l)) (neg (old l)) ::
      triple here (neg next) (neg next) :: chain row (i+1) ls

def clause3 (j : Nat) (ls : List (Lit A)) :=
  triple (flag j 0) (flag j 0) (flag j 0) :: chain j 0 ls

theorem chain_spec (v : AuxVar A → Bool) (row i : Nat) (ls : List (Lit A)) :
    models3 v (chain row i ls) ↔ ∀ j ≤ ls.length,
      (v (.inr (row,i+j))=true ↔ satClause (v ∘ Sum.inl) (ls.drop j)) := by
  induction ls generalizing i with
  | nil =>
    simp only [chain,models3_cons,triple_sat]
    simp [models3,satClause,satLit,neg,flag]
  | cons l ls ih =>
    have node : models3 v (chain row i (l::ls)) ↔
        ((v (.inr (row,i))=true ↔ satLit (v ∘ Sum.inl) l ∨ v (.inr (row,i+1))=true) ∧
        models3 v (chain row (i+1) ls)) := by
      simp only [chain,models3_cons,triple_sat]
      simp only [satLit,neg,old,withSign,flag,Function.comp_apply]
      cases v (.inr (row,i)) <;> cases v (.inr (row,i+1)) <;> cases v (.inl l.1) <;>
        cases l.2 <;> simp
    rw [node,ih]
    have lead : satClause (v ∘ Sum.inl) (l::ls) ↔
        satLit (v ∘ Sum.inl) l ∨ satClause (v ∘ Sum.inl) ls := by simp [satClause]
    constructor
    · rintro ⟨head,tail⟩ j hj
      cases j with
      | zero =>
        have t := tail 0 (Nat.zero_le _)
        simpa [lead,t] using head
      | succ j =>
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail j (by simpa using hj)
    · intro all
      have hd := all 0 (Nat.zero_le _)
      have tl := all 1 (by simp)
      constructor
      · simp [lead] at hd
        simpa using hd.trans (or_congr_right (by simpa using tl.symm))
      · intro j hj
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using all (j+1) (by simpa using hj)

def toTriplesAux (row : Nat) : CNF A → List (Triple (AuxVar A))
  | [] => []
  | c::cs => clause3 row c ++ toTriplesAux (row+1) cs

theorem rows_spec (v : AuxVar A → Bool) (row : Nat) (F : CNF A) :
    models3 v (toTriplesAux row F) ↔ ∀ j (h : j<F.length),
      v (.inr (row+j,0))=true ∧ ∀ k ≤ F[j].length,
        (v (.inr (row+j,k))=true ↔ satClause (v ∘ Sum.inl) (F[j].drop k)) := by
  induction F generalizing row with
  | nil => simp [toTriplesAux,models3]
  | cons c cs ih =>
    have split : models3 v (toTriplesAux row (c::cs)) ↔
        (v (.inr (row,0))=true ∧ models3 v (chain row 0 c)) ∧ models3 v (toTriplesAux (row+1) cs) := by
      simp only [toTriplesAux,clause3,models3_app,models3_cons,triple_sat]
      simp [satLit,flag]
    rw [split,chain_spec,ih]
    constructor
    · rintro ⟨⟨first,one⟩,more⟩ j hj
      cases j with
      | zero => simpa using And.intro first one
      | succ j => simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using more j (by simpa using hj)
    · intro all
      exact ⟨by simpa using all 0 (by simp),fun j hj => by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using all (j+1) (by simpa using hj)⟩

theorem toTriples_sat (F : CNF A) : (∃ v, models v F) ↔ ∃ v, models3 v (toTriplesAux 0 F) := by
  constructor
  · rintro ⟨v,ok⟩
    let val : AuxVar A → Bool
      | .inl a => v a
      | .inr (j,k) => ((F[j]?.getD []).drop k).any fun l => v l.1==l.2
    refine ⟨val,(rows_spec ..).mpr ?_⟩
    intro j hj
    simp [val,List.getElem?_eq_getElem hj,List.any_eq_true,satClause,satLit,
      Function.comp_def,show ∃ l∈F[j], v l.1=l.2 from ok _ (List.getElem_mem hj)]
  · rintro ⟨v,ok⟩
    refine ⟨v ∘ Sum.inl,?_⟩
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hc
    obtain ⟨first,all⟩ := (rows_spec ..).mp ok j hj
    simpa using (all 0 (Nat.zero_le _)).mp first

@[simp] theorem chain_length (row i : Nat) (ls : List (Lit A)) :
    (chain row i ls).length=3*ls.length+1 := by
  induction ls generalizing i with
  | nil => rfl
  | cons l ls ih => simp [chain,ih,Nat.mul_succ]

theorem triples_length (row : Nat) (F : CNF A) :
    (toTriplesAux row F).length = 3*(F.map List.length).sum+2*F.length := by
  induction F generalizing row with
  | nil => rfl
  | cons c cs ih =>
    simp [toTriplesAux,clause3,ih,Nat.mul_add]; omega

end DiceReduction.Cook
