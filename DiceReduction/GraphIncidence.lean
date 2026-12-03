import DiceReduction.GraphEmbedding

namespace DiceReduction.Graph
open Plane

/-- A nonempty fan of up to two incident source arcs, in clockwise order. -/
structure Ports (A) where
  first : A
  extra : Option A
  distinct : extra ≠ some first

def Ports.last {A} (p : Ports A) := p.extra.getD p.first
def Ports.list {A} (p : Ports A) := p.first :: p.extra.toList
def Ports.size {A} (p : Ports A) := if p.extra.isSome then 2 else 1
def Ports.nth {A} (p : Ports A) (i : Nat) := if i=0 then p.first else p.last
def Ports.single {A} (x : A) : Ports A := ⟨x,none,by simp⟩

def Ports.map {A B} (p : Ports A) (f : A→B) (inj : ∀ ⦃a b⦄, f a=f b → a=b) : Ports B :=
  ⟨f p.first,p.extra.map f,by
    cases h : p.extra with
    | none => simp
    | some v =>
      simp only [Option.map_some',ne_eq,Option.some.injEq]
      exact fun eqv => p.distinct ((inj eqv) ▸ h)⟩

@[simp] theorem Ports.map_list {A B} (p : Ports A) (f : A→B) (inj) :
    (p.map f inj).list = p.list.map f := by cases h : p.extra <;> simp [list,map,h]

@[simp] theorem Ports.map_last {A B} (p : Ports A) (f : A→B) (inj) :
    (p.map f inj).last = f p.last := by cases h : p.extra <;> simp [last,map,h]

@[simp] theorem Ports.map_size {A B} (p : Ports A) (f : A→B) (inj) :
    (p.map f inj).size = p.size := by cases h : p.extra <;> simp [size,map,h]

@[simp] theorem Ports.map_nth {A B} (p : Ports A) (f : A→B) (inj) (i) :
    (p.map f inj).nth i = f (p.nth i) := by by_cases z : i=0 <;> simp [nth,map,z,last,Option.getD_map]

theorem Ports.small {A} (p : Ports A) : p.size=1 ∨ p.size=2 := by
  cases h : p.extra <;> simp [size,h]

theorem Ports.nth_mem {A} (p : Ports A) (i) : p.nth i ∈ p.list := by
  cases h : p.extra <;> by_cases z : i=0 <;> simp [nth,list,last,h,z]

def Ports.index {A} [DecidableEq A] (p : Ports A) (x : A) : Fin p.size :=
  ⟨if x=p.first ∨ p.extra.isNone then 0 else 1,by
    cases h : p.extra <;> by_cases z : x=p.first <;> simp [size,h,z]⟩

theorem Ports.index_value {A} [DecidableEq A] (p : Ports A) {x : A} (mem : x∈p.list) :
    p.nth (p.index x).val = x := by
  cases h : p.extra <;> by_cases z : x=p.first <;> simp [list,h,z] at mem <;>
    simp_all [nth,index,last]

theorem Ports.nth_injective {A} (p : Ports A) {i j : Fin p.size} (e : p.nth i = p.nth j) : i=j := by
  apply Fin.ext
  have iv := i.isLt
  have jv := j.isLt
  cases h : p.extra with
  | none => simp [size,h] at iv jv; omega
  | some b =>
    have ne : p.first ≠ b := fun eqv => p.distinct (eqv ▸ h)
    simp [size,h] at iv jv
    by_cases iz : i.val=0 <;> by_cases jz : j.val=0 <;>
      simp [nth,last,h,iz,jz,ne,Ne.symm ne] at e <;> omega

structure Incidence (n : Nat) where
  outgoing : Fin n → Ports (Fin n)
  incoming : Fin n → Ports (Fin n)
  arcs : ∀ i j, j∈(outgoing i).list ↔ i∈(incoming j).list

namespace Incidence

def options {n} (I : Incidence n) : Options n where
  arity i := (I.outgoing i).size
  dest i w := (I.outgoing i).nth w
  mainSlot i w := decide (i=(I.incoming ((I.outgoing i).nth w)).first)

theorem small {n} (I : Incidence n) : Small I.options := fun i => (I.outgoing i).small

def arrow {n} (I : Incidence n) (i j : Fin n) : Arrow I.options :=
  ⟨i,(I.outgoing i).index j⟩

theorem arrow_target {n} (I : Incidence n) {i j} (h : i∈(I.incoming j).list) :
    (I.arrow i j).target = j :=
  (I.outgoing i).index_value ((I.arcs i j).mpr h)

theorem near_mem {n} (I : Incidence n) (j) : (I.incoming j).first∈(I.incoming j).list := by simp [Ports.list]

theorem far_mem {n} (I : Incidence n) {j i} (h : (I.incoming j).extra=some i) :
    i∈(I.incoming j).list := by simp [Ports.list,h]

theorem arrow_eta {n} (I : Incidence n) (e : Arrow I.options) :
    I.arrow e.tail e.target=e := by
  obtain ⟨i,w⟩ := e
  unfold arrow; congr 1
  apply (I.outgoing i).nth_injective
  exact (I.outgoing i).index_value ((I.outgoing i).nth_mem _)

theorem arrow_eq_near {n} (I : Incidence n) (e : Arrow I.options) :
    e = I.arrow (I.incoming e.target).first e.target ↔ e.tail = (I.incoming e.target).first := by
  constructor
  · intro h; exact congrArg Arrow.tail h
  · intro h
    calc e = I.arrow e.tail e.target := (I.arrow_eta e).symm
         _ = _ := by rw [h]

def fan {n} (I : Incidence n) : Fan I.options where
  near j := I.arrow (I.incoming j).first j
  far j := (I.incoming j).extra.map (fun i => I.arrow i j)
  nearTarget j := I.arrow_target (I.near_mem j)
  farTarget j e hit := by
    obtain ⟨i,hi,rfl⟩ := Option.map_eq_some'.mp hit
    exact I.arrow_target (I.far_mem hi)
  different j := by
    intro hit
    obtain ⟨i,hi,eqv⟩ := Option.map_eq_some'.mp hit
    have iden : i=(I.incoming j).first := congrArg Arrow.tail eqv
    exact (I.incoming j).distinct (iden ▸ hi)
  all e := by
    have mem := (I.arcs e.tail e.target).mp ((I.outgoing e.tail).nth_mem e.choice)
    rcases List.mem_cons.mp mem with near|far
    · exact Or.inl ((I.arrow_eq_near e).mpr near)
    · have listed := Option.mem_toList.mp far
      exact Or.inr (Option.map_eq_some'.mpr ⟨e.tail,listed,I.arrow_eta _⟩)
  side e := decide_eq_decide.mpr (I.arrow_eq_near e).symm

end Incidence
end DiceReduction.Graph