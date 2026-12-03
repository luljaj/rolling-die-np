import DiceReduction.FiniteSAT

namespace DiceReduction.Cook

def trueLit (a : A) : Lit A := (a,true)
def falseLit (a : A) : Lit A := (a,false)

theorem models_append (v : A → Bool) (left right : CNF A) :
    models v (left++right) ↔ models v left ∧ models v right := by
  simp [models,List.mem_append,or_imp,forall_and]

theorem models_each (v : A → Bool) (xs : List B) (f : B → CNF A) :
    models v (xs.flatMap f) ↔ ∀ x ∈ xs, models v (f x) := by
  constructor
  · intro ok x hx c hc; exact ok _ (List.mem_flatMap.mpr ⟨x,hx,hc⟩)
  · intro ok c hc; obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hc; exact ok _ hx _ h

def every (n : Nat) (f : Fin n → CNF A) : CNF A := (List.finRange n).flatMap f

@[simp] theorem fin_listed (i : Fin n) : i ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

theorem sat_cons (v : A → Bool) (x : Lit A) (xs : List (Lit A)) :
    satClause v (x::xs) ↔ satLit v x ∨ satClause v xs := by simp [satClause]

@[simp] theorem sat_nil (v : A → Bool) : ¬ satClause v [] := by simp [satClause]

theorem sat_map (v : A → Bool) (as : List B) (f : B → Lit A) :
    satClause v (as.map f) ↔ ∃ x ∈ as, satLit v (f x) := by
  constructor
  · rintro ⟨_,mem,sat⟩; obtain ⟨a,hm,rfl⟩ := List.mem_map.mp mem; exact ⟨_,hm,sat⟩
  · rintro ⟨a,mem,sat⟩; exact ⟨_,List.mem_map_of_mem mem,sat⟩

theorem models_every (v : A → Bool) (n : Nat) (f : Fin n → CNF A) :
    models v (every n f) ↔ ∀ i, models v (f i) := by
  simp [every,models_each]

def assertVar (a : A) : CNF A := [[trueLit a]]
theorem models_assert (v : A → Bool) (a : A) : models v (assertVar a) ↔ v a=true := by
  simp [models,assertVar,trueLit,satClause,satLit]

/-- A Horn clause encoding one local transition or a tape-copy constraint. -/
def impliesVar (prem : List A) (out : A) : CNF A := [trueLit out::prem.map falseLit]

theorem models_implies (v : A → Bool) (prem : List A) (out : A) :
    models v (impliesVar prem out) ↔ (∀ a ∈ prem,v a=true) → v out=true := by
  simp only [models,impliesVar,List.mem_singleton,forall_eq,sat_cons,sat_map,satLit,trueLit,falseLit]
  cases h : v out <;> simp [h]

def choiceRow (n : Nat) (name : Fin n → A) : CNF A :=
  ((List.finRange n).map (fun i => trueLit (name i))) ::
    every n (fun i => every n fun j =>
      if i=j then [] else [[falseLit (name i),falseLit (name j)]])

theorem models_choice (v : A → Bool) (n : Nat) (name : Fin n → A) :
    models v (choiceRow n name) ↔ ∃ i, ∀ j, v (name j)=decide (j=i) := by
  have test : models v (choiceRow n name) ↔
      (∃ i, v (name i)=true) ∧ ∀ i j, i≠j → (v (name i)=false ∨ v (name j)=false) := by
    simp only [choiceRow,models,List.mem_cons,forall_eq_or_imp]
    change (_ ∧ models v (every n _)) ↔ _
    rw [models_every]
    simp only [models_every]
    simp only [sat_map,satLit,trueLit,fin_listed,true_and]
    constructor
    · rintro ⟨h,rest⟩; refine ⟨h,fun i j ne => ?_⟩
      simpa [ne,models,sat_cons,satLit,falseLit] using rest i j
    · rintro ⟨h,rest⟩; refine ⟨h,fun i j => ?_⟩
      by_cases eq : i=j
      · simp [eq,models]
      · simpa [eq,models,sat_cons,satLit,falseLit] using rest i j eq
  rw [test]
  constructor
  · rintro ⟨⟨i,hi⟩,unique⟩
    refine ⟨i,fun j => ?_⟩
    by_cases eq : j=i
    · simp [eq,hi]
    · simpa [eq] using (unique j i eq).resolve_right (by simp [hi])
  · rintro ⟨i,ok⟩
    refine ⟨⟨i,by simp [ok]⟩,fun j k ne => ?_⟩
    by_cases eq : j=i
    · exact Or.inr (by simp [ok,show k≠i from fun h => ne (eq.trans h.symm)])
    · exact Or.inl (by simp [ok,eq])

/-- A nondeterministic, one-tape Turing machine. Its finite transition
    table has two alternatives per state and read symbol. The left end of
    the semi-infinite tape is clamped at position zero. -/
inductive Motion | left | stay | right deriving DecidableEq

structure Turing (states symbols : Nat) where
  initial : Fin states
  accept : Fin states → Bool
  blank : Fin symbols
  inputSymbol : Bool → Fin symbols
  transition : Fin states → Fin symbols → Bool → Fin states × Fin symbols × Motion

structure Config (q a : Nat) where
  state : Fin q
  head : Nat
  tape : Nat → Fin a

def Motion.move : Motion → Nat → Nat
  | .left, x => x-1
  | .stay, x => x
  | .right, x => x+1

def Turing.start (M : Turing q a) (input : List Bool) : Config q a :=
  ⟨M.initial,0,fun x => (input[x]?.map M.inputSymbol).getD M.blank⟩

def Turing.step (M : Turing q a) (c : Config q a) (choice : Bool) : Config q a :=
  let (state,d,m) := M.transition c.state (c.tape c.head) choice
  ⟨state,m.move c.head,fun x => if x=c.head then d else c.tape x⟩

def Turing.execute (M : Turing q a) (input : List Bool) (choice : Nat → Bool) : Nat → Config q a
  | 0 => M.start input
  | t+1 => M.step (M.execute input choice t) (choice t)

theorem Turing.head_bound (M : Turing q a) (input : List Bool) (choice : Nat → Bool) (t : Nat) :
    (M.execute input choice t).head ≤ t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ t ih =>
    change ((M.transition _ _ _).2.2.move _ ≤ t+1)
    cases (M.transition _ _ _).2.2 <;> simp [Motion.move] <;> omega

def Turing.acceptsBy (M : Turing q a) (x : List Bool) (t : Nat) : Prop :=
  ∃ choice, ∃ j≤t, M.accept (M.execute x choice j).state=true

end DiceReduction.Cook
