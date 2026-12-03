import DiceReduction.TapeStackRecognizer

namespace DiceReduction.Cook.Tape.Stacks

class Listed (α : Type) where
  listing : Listing α

instance (n : Nat) : Listed (Fin n) := ⟨Listing.fin n⟩
instance : Listed Unit := ⟨⟨[()],fun u => by cases u; simp⟩⟩
instance : Listed Bool := ⟨Listing.bool⟩
instance [Listed A] : Listed (Option A) := ⟨Listing.option Listed.listing⟩
instance [Listed A] [Listed B] : Listed (A×B) := ⟨Listing.prod Listed.listing Listed.listing⟩

def listSum (a : Listing A) (b : Listing B) : Listing (Sum A B) :=
  ⟨a.values.map Sum.inl ++ b.values.map Sum.inr,fun c => by cases c <;> simp [a.complete,b.complete]⟩

def listSigma {A} {F : A → Type} (a : Listing A) (f : ∀ i, Listing (F i)) : Listing (Sigma F) :=
  ⟨a.values.flatMap (fun i => (f i).values.map (Sigma.mk i)), fun ⟨i,x⟩ =>
    List.mem_flatMap.mpr ⟨i,a.complete i,List.mem_map.mpr ⟨x,(f i).complete x,rfl⟩⟩⟩

instance [Listed A] [Listed B] : Listed (Sum A B) := ⟨listSum Listed.listing Listed.listing⟩

inductive Action (Γ I X : Type)
  | fail
  | send (x : X)
  | choose (left right : X)
  | push (i : I) (d : Γ) (x : X)
  | pop (i : I) (x : Option Γ → X)

def Action.map (f : X → Y) : Action Γ I X → Action Γ I Y
  | .fail => .fail
  | .send x => .send (f x)
  | .choose a b => .choose (f a) (f b)
  | .push i d x => .push i d (f x)
  | .pop i next => .pop i (fun d => f (next d))

def Action.exec [DecidableEq I] : Action Γ I X → Memory Γ I → Bool → Option (X × Memory Γ I)
  | .fail,_,_ => none
  | .send x,m,_ => some (x,m)
  | .choose a b,m,c => some (if c then b else a,m)
  | .push i d x,m,_ => some (x,set m i (d::m i))
  | .pop i x,m,_ => some (x (m i).head?,set m i (m i).tail)

theorem Action.map_exec [DecidableEq I] (f : X → Y) (a : Action Γ I X) (m : Memory Γ I) (b : Bool) :
    (a.map f).exec m b = (a.exec m b).map (fun z => (f z.1,z.2)) := by
  cases a <;> cases b <;> rfl

/-- Every internal state has a finite enumeration. A single state executes
only one primitive stack instruction. A successful return carries finite data. -/
structure Routine (Γ I R : Type) where
  S : Type
  states : Listing S
  init : S
  op : S → Action Γ I (S ⊕ R)

namespace Routine

inductive Runs [DecidableEq I] (P : Routine Γ I R) :
    P.S → Memory Γ I → Nat → R → Memory Γ I → Prop
  | done {q m b out m'} : (P.op q).exec m b = some (.inr out,m') → Runs P q m 1 out m'
  | more {q m b p k t out m'} : (P.op q).exec m b = some (.inl p,k) →
      Runs P p k t out m' → Runs P q m (t+1) out m'

abbrev Run [DecidableEq I] (P : Routine Γ I R) := Runs P P.init

def atom (a : Action Γ I R) : Routine Γ I R :=
  ⟨Unit,Listed.listing,(),fun _ => a.map Sum.inr⟩

theorem atom_iff [DecidableEq I] (a : Action Γ I R) :
    (atom a).Run m t out final ↔ t=1 ∧ ∃ choice, a.exec m choice=some (out,final) := by
  constructor
  · intro h
    cases h with
    | @done _ _ b _ _ yes =>
      rw [show (atom a).op _ = a.map Sum.inr by rfl,Action.map_exec] at yes
      cases e : a.exec m b <;> simp_all
      next p => cases p; simp_all; cases b <;> simp_all
    | @more q m b p k t out m' yes _ =>
      rw [show (atom a).op _ = a.map Sum.inr by rfl,Action.map_exec] at yes
      cases a.exec m b <;> simp_all
  · rintro ⟨rfl,b,yes⟩
    exact .done (b:=b) (by simp [atom,Action.map_exec,yes])

def pure (x : R) : Routine Γ I R := atom (.send x)
def fail : Routine Γ I R := atom .fail
def push (i : I) (d : Γ) : Routine Γ I Unit := atom (.push i d ())
def pop (i : I) : Routine Γ I (Option Γ) := atom (.pop i id)
def toss : Routine Γ I Bool := atom (.choose false true)

private def routeBind {P : Routine Γ I A} (f : A → Routine Γ I B) :
    P.S ⊕ A → (P.S ⊕ (Σ a, (f a).S)) ⊕ B
  | .inl s => .inl (.inl s)
  | .inr a => .inl (.inr ⟨a,(f a).init⟩)

private def routeSub {P : Routine Γ I A} {f : A → Routine Γ I B} (a : A) :
    (f a).S ⊕ B → (P.S ⊕ (Σ a, (f a).S)) ⊕ B
  | .inl s => .inl (.inr ⟨a,s⟩)
  | .inr b => .inr b

def bind [Listed A] (P : Routine Γ I A) (f : A → Routine Γ I B) : Routine Γ I B where
  S := P.S ⊕ (Σ a, (f a).S)
  states := listSum P.states (listSigma Listed.listing (fun a => (f a).states))
  init := .inl P.init
  op
    | .inl s => (P.op s).map (routeBind f)
    | .inr ⟨a,s⟩ => ((f a).op s).map (routeSub a)

private theorem sub_complete [DecidableEq I] [Listed A] (P : Routine Γ I A) (f : A → Routine Γ I B)
    (a : A) {s : (f a).S} (h : (f a).Runs s m t b last) :
    (bind P f).Runs (.inr ⟨a,s⟩) m t b last := by
  induction h with
  | @done s m choice b m' yes =>
    exact .done (b:=choice) (by simp [bind,Action.map_exec,yes,routeSub])
  | @more s m choice p k t b m' yes h ih =>
    exact .more (b:=choice) (by simp [bind,Action.map_exec,yes,routeSub]) ih

private theorem bind_complete [DecidableEq I] [Listed A] (P : Routine Γ I A) (f : A → Routine Γ I B)
    {s : P.S} (h : P.Runs s m t a mid) (j : (f a).Run mid u b last) :
    (bind P f).Runs (.inl s) m (u+t) b last := by
  induction h with
  | @done s m choice a mid yes =>
    exact .more (b:=choice) (by simp [bind,Action.map_exec,yes,routeBind]) (sub_complete P f a j)
  | @more s m choice p k t a m' yes h ih =>
    exact .more (b:=choice) (by simp [bind,Action.map_exec,yes,routeBind]) (ih j)

private theorem bind_sound [DecidableEq I] [Listed A] (P : Routine Γ I A) (f : A → Routine Γ I B)
    {s : (bind P f).S} (h : (bind P f).Runs s m t b last) :
    match s with
    | .inl a => ∃ u v x mid, t=v+u ∧ P.Runs a m u x mid ∧ (f x).Run mid v b last
    | .inr ⟨x,a⟩ => (f x).Runs a m t b last := by
  induction h with
  | @done s m choice b last yes =>
    cases s with
    | inl a =>
      simp only [bind,Action.map_exec] at yes
      cases e : (P.op a).exec m choice with
      | none => simp [e] at yes
      | some res => rcases res with ⟨_ | x,m'⟩ <;> simp [e,routeBind] at yes
    | inr row =>
      rcases row with ⟨x,a⟩
      simp only [bind,Action.map_exec] at yes
      cases e : ((f x).op a).exec m choice with
      | none => simp [e] at yes
      | some res =>
        rcases res with ⟨p | v,m'⟩ <;> simp [e,routeSub] at yes
        obtain ⟨rfl,rfl⟩ := yes
        exact .done e
  | @more s m choice k m' t b last yes _ ih =>
    cases s with
    | inl a =>
      simp only [bind,Action.map_exec] at yes
      cases e : (P.op a).exec m choice with
      | none => simp [e] at yes
      | some res =>
        rcases res with ⟨p | x,mid⟩ <;> simp [e,routeBind] at yes
        · obtain ⟨rfl,rfl⟩ := yes
          obtain ⟨u,v,x,m2,eq,a1,a2⟩ := ih
          exact ⟨u+1,v,x,m2,by omega,.more e a1,a2⟩
        · obtain ⟨rfl,rfl⟩ := yes
          exact ⟨1,t,x,mid,rfl,.done e,ih⟩
    | inr row =>
      rcases row with ⟨x,a⟩
      simp only [bind,Action.map_exec] at yes
      cases e : ((f x).op a).exec m choice with
      | none => simp [e] at yes
      | some res =>
        rcases res with ⟨p | v,mid⟩ <;> simp [e,routeSub] at yes
        obtain ⟨rfl,rfl⟩ := yes
        exact .more e ih

theorem bind_iff [DecidableEq I] [Listed A] (P : Routine Γ I A) (f : A → Routine Γ I B) :
    (bind P f).Run m t b last ↔ ∃ u v x mid, t=v+u ∧ P.Run m u x mid ∧ (f x).Run mid v b last :=
  ⟨bind_sound P f,fun ⟨_,_,_,_,eq,h,j⟩ => eq ▸ bind_complete P f h j⟩

end Routine
end DiceReduction.Cook.Tape.Stacks
