import DiceReduction.PlesnikCrossing

namespace DiceReduction.Plesnik

/-- The Boolean sign is true for a positive occurrence. Repeated literals and
    repeated clauses are allowed. Clause indices distinguish every occurrence. -/
abbrev Literal (n : Nat) := Fin n × Bool
abbrev Clause (n : Nat) := Fin 3 → Literal n
abbrev Formula (n : Nat) := List (Clause n)

def satisfies {n} (v : Fin n → Bool) (F : Formula n) : Prop :=
  ∀ C ∈ F, ∃ i, v (C i).1=(C i).2

/-- The cyclic skeleton of Figure 1, interpreted at its named couplings.
    Each literal position uses the bypass of its Figure 2 path for the inner
    XOR line. The two variable positions are coupled on their outside arcs.
    Each displayed XOR relation has two concrete Figure 4 paths as witnesses. -/
structure Skeleton {n : Nat} (F : Formula n) where
  clausePath : Fin F.length → List (Fin 24)
  leftVariable : Fin n → Bool → Bool
  clauseCover : ∀ j, ThreeOr.Spanning (clausePath j)
  opposite : ∀ x, ExclusiveOr.Realizes (!(leftVariable x true)) (!(leftVariable x false))
  link : ∀ j i, ExclusiveOr.Realizes (ThreeOr.bit (ThreeOr.bypass (clausePath j)) i)
    (leftVariable (F[j.val] i).1 (F[j.val] i).2)

private def value {n} (v : Fin n→Bool) (l : Literal n) : Bool := v l.1==l.2

private theorem triple (f : Fin 3 → Bool) (i : Fin 3) :
    ThreeOr.bit (f 0,f 1,f 2) i=f i := by
  have tab : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
  rcases tab i with rfl|rfl|rfl <;> rfl

private theorem clauseChoice {C : Clause n} {v : Fin n→Bool} (h : ∃ i,v (C i).1=(C i).2) :
    ∃ p, ThreeOr.Spanning p ∧ ∀ i, ThreeOr.bit (ThreeOr.entry p) i=value v (C i) := by
  let f := fun i => value v (C i)
  obtain ⟨i,hi⟩ := h
  have someBit : f 0=true ∨ f 1=true ∨ f 2=true := by
    have tab : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
    have eq : f i=true := beq_iff_eq.mpr hi
    rcases tab i with rfl|rfl|rfl <;> simp [eq]
  obtain ⟨p,hp,eq⟩ := (ThreeOr.exact_patterns (f 0) (f 1) (f 2)).mpr someBit
  exact ⟨p,hp,fun i => eq ▸ triple f i⟩

private theorem nonzero {p} (hp : ThreeOr.Spanning p) : ∃ i, ThreeOr.bit (ThreeOr.entry p) i=true := by
  generalize eq : ThreeOr.entry p=s
  obtain ⟨a,b,c⟩ := s
  rcases (ThreeOr.exact_patterns a b c).mp ⟨p,hp,eq⟩ with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

/-- SAT exactly characterizes the coupled skeleton, with actual directed
    path witnesses for every clause and XOR. This theorem is prior to replacing
    all couplings inside one host graph and to proving its embedding planar. -/
theorem skeleton_iff_satisfiable {n} (F : Formula n) :
    Nonempty (Skeleton F) ↔ ∃ v, satisfies v F := by
  constructor
  · rintro ⟨s⟩
    refine ⟨fun x => s.leftVariable x true,?_⟩
    intro C mem
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
    let k : Fin F.length := ⟨j,hj⟩
    obtain ⟨i,hi⟩ := nonzero (s.clauseCover k)
    have linked := (ExclusiveOr.realizes_iff _ _).mp (s.link k i)
    rw [ThreeOr.bypass_opposite (s.clauseCover k) i,hi] at linked
    let lit := F[j] i
    change (!true) ≠ s.leftVariable lit.1 lit.2 at linked
    have neg := (ExclusiveOr.realizes_iff _ _).mp (s.opposite lit.1)
    refine ⟨i,?_⟩
    change s.leftVariable lit.1 true=lit.2
    cases sign : lit.2 <;> simp [sign] at linked <;> cases a : s.leftVariable lit.1 true <;>
      cases b : s.leftVariable lit.1 false <;> simp_all
  · rintro ⟨v,assignment⟩
    have localPath (j : Fin F.length) := clauseChoice (assignment F[j.val] (List.getElem_mem _))
    let p := fun j => Classical.choose (localPath j)
    have verified (j) := Classical.choose_spec (localPath j)
    refine ⟨⟨p,(fun x sign => value v (x,sign)),fun j => (verified j).1,?_,?_⟩⟩
    · intro x; rw [ExclusiveOr.realizes_iff]
      dsimp [value]; cases v x <;> decide
    · intro j i
      rw [ExclusiveOr.realizes_iff,ThreeOr.bypass_opposite (verified j).1 i,(verified j).2 i]
      change (!(value v (F[j.val] i)))≠value v (F[j.val] i)
      cases value v (F[j.val] i) <;> decide

end DiceReduction.Plesnik
