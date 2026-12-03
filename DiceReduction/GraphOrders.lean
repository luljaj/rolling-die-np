import DiceReduction.GraphContacts

namespace DiceReduction.Graph

/-- Enumerate all allowed targets. Supplying a desired order for both
fingers is independent of which target is subsequently selected. -/
def candidateList {n} (D : Main n → Main n → Prop) [DecidableRel D]
    (i : Fin n) : List (Fin n) := (List.finRange n).filter (fun j => decide (D i.castSucc j.succ))

def optionsOf {n} (D : Main n → Main n → Prop) [DecidableRel D]
    (side : Fin n → Fin n → Bool) : Options n where
  arity i := (candidateList D i).length
  dest i w := (candidateList D i).get w
  mainSlot i w := side i ((candidateList D i).get w)

theorem listed_options {n} (D : Main n → Main n → Prop) [DecidableRel D]
    (side : Fin n → Fin n → Bool) : ListsArcs (optionsOf D side) D := by
  intro i j
  have mem : j ∈ candidateList D i ↔ D i.castSucc j.succ := by
    have h : j ∈ List.finRange n := List.mem_ofFn.mpr ⟨j,rfl⟩
    simp [candidateList,h]
  constructor
  · intro h
    obtain ⟨k,hk,he⟩ := List.getElem_of_mem (mem.mpr h)
    exact ⟨⟨k,hk⟩,he⟩
  · rintro ⟨k,rfl⟩
    exact mem.mp (List.get_mem _ _)

/-- The input is an ordinary cyclic list on each vertex disk. The mark of
an isolated vertex is its sole entry. -/
structure DiskLists {n} (O : Options n) where
  ring : Vertex n → List (Contact O)
  nodup : ∀ d, (ring d).Nodup
  belongs : ∀ d c, c ∈ ring d ↔ disk c = d

namespace DiskLists

private theorem lookup_index {A} [DecidableEq A] {l : List A} (nd : l.Nodup)
    (i : Nat) (h : i < l.length) : l.idxOf l[i] = i := by
  induction l generalizing i with
  | nil => simp at h
  | cons a as ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < as.length := by simpa using h
      have ne : a ≠ as[i] := fun e => fresh (e ▸ (List.getElem_mem hi))
      simpa [List.idxOf_cons, cond_eq_if, beq_iff_eq, ne, Ne.symm ne] using congrArg Nat.succ (ih rest i hi)

private theorem index_lookup {A} [DecidableEq A] {l : List A} (nd : l.Nodup) (a : A)
    (h : a ∈ l) : l[l.idxOf a]'(List.idxOf_lt_length h) = a := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem h
  simp [lookup_index nd i hi]

def next {n O} (L : @DiskLists n O) (c : Contact O) : Contact O :=
  let ring := L.ring (disk c)
  have member := (L.belongs (disk c) c).mpr rfl
  have pos : 0 < ring.length := List.length_pos_of_mem member
  ring[(ring.idxOf c + 1) % ring.length]'(Nat.mod_lt _ pos)

theorem next_at {n O} (L : @DiskLists n O) (d : Vertex n)
    (i : Nat) (hi : i < (L.ring d).length) :
    L.next ((L.ring d)[i]) =
      (L.ring d)[(i+1) % (L.ring d).length]'(Nat.mod_lt _ (by omega)) := by
  let c := (L.ring d)[i]
  have hc : disk c = d := (L.belongs _ _).mp (List.getElem_mem hi)
  change L.next c = _
  unfold next
  simp only [hc]
  simp [c,lookup_index (L.nodup d) i hi]

private theorem next_home {n O} (L : @DiskLists n O) (c : Contact O) :
    disk (L.next c) = disk c := by
  apply (L.belongs _ _).mp
  exact List.getElem_mem _

private theorem all_at {n O} (L : @DiskLists n O) (d : Vertex n)
    (i k : Nat) (hi : i < (L.ring d).length) :
    steps L.next k ((L.ring d)[i]) =
    (L.ring d)[(i+k) % (L.ring d).length]'(Nat.mod_lt _ (by omega)) := by
  induction k with
  | zero => simp [steps,Nat.mod_eq_of_lt hi]
  | succ k ih =>
    change L.next (steps L.next k _) = _
    rw [ih,next_at]
    simp [Nat.mod_add_mod,Nat.add_assoc]

def order {n O} (L : @DiskLists n O) : DiskOrder O where
  next := L.next
  home := next_home L
  inj a b he := by
    have hab : disk a = disk b := by
      rw [← next_home L a, ← next_home L b,he]
    let ring := L.ring (disk b)
    have ma : a ∈ ring := (L.belongs _ _).mpr hab
    have mb : b ∈ ring := (L.belongs _ _).mpr rfl
    obtain ⟨i,hi,hie⟩ := List.getElem_of_mem ma
    obtain ⟨j,hj,hje⟩ := List.getElem_of_mem mb
    have equiv := he
    rw [← hie,← hje] at equiv
    change L.next ((L.ring (disk b))[i]) = L.next ((L.ring (disk b))[j]) at equiv
    rw [next_at,next_at] at equiv
    have idx := congrArg ring.idxOf equiv
    have pos : 0 < ring.length := by omega
    change ring.idxOf (ring[(i+1)%ring.length]'(Nat.mod_lt _ pos)) = ring.idxOf (ring[(j+1)%ring.length]'(Nat.mod_lt _ pos)) at idx
    rw [lookup_index (L.nodup _) _ _, lookup_index (L.nodup _) _ _] at idx
    have eqij : i = j := by
      by_cases pi : i+1 < ring.length <;> by_cases pj : j+1 < ring.length
      · rw [Nat.mod_eq_of_lt pi,Nat.mod_eq_of_lt pj] at idx; omega
      · have eqj : j+1 = ring.length := by omega
        rw [Nat.mod_eq_of_lt pi,eqj,Nat.mod_self] at idx; omega
      · have eqi : i+1 = ring.length := by omega
        rw [Nat.mod_eq_of_lt pj,eqi,Nat.mod_self] at idx; omega
      · omega
    exact hie.symm.trans (eqij ▸ hje)
  cycles a b hab := by
    let ring := L.ring (disk b)
    have ma : a ∈ ring := (L.belongs _ _).mpr hab
    have mb : b ∈ ring := (L.belongs _ _).mpr rfl
    obtain ⟨i,hi,hie⟩ := List.getElem_of_mem ma
    obtain ⟨j,hj,hje⟩ := List.getElem_of_mem mb
    refine ⟨ring.length-i+j,?_⟩
    rw [← hie]
    change steps L.next _ ((L.ring (disk b))[i]) = b
    rw [all_at]
    have eqv : i+(ring.length-i+j) = ring.length+j := by omega
    change ring[(i+(ring.length-i+j))%ring.length]'(Nat.mod_lt _ (by omega)) = b
    simpa [eqv,Nat.add_mod_left,Nat.mod_eq_of_lt hj] using hje

/-- Keep the last occurrence of each contact. A supplied complete cyclic
list is consequently preserved when it follows the fallback enumeration. -/
private def clean {A} [DecidableEq A] : List A → List A
  | [] => []
  | a::as => if a ∈ as then clean as else a :: clean as

private theorem clean_mem {A} [DecidableEq A] (a : A) (xs : List A) :
    a ∈ clean xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [clean]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simp [clean,h,ih]; exact fun he => he ▸ h
    · simp [clean,h,ih]

private theorem clean_nodup {A} [DecidableEq A] (xs : List A) : (clean xs).Nodup := by
  induction xs with
  | nil => simp [clean]
  | cons a xs ih => by_cases h : a ∈ xs <;> simp [clean,h,List.nodup_cons,clean_mem,ih]

/-- Build valid orders from any raw lists. When they list exactly the
incident contacts once, the chosen order is unchanged. -/
def fromRaw {n} (O : Options n) (raw : Vertex n → List (Contact O)) : DiskLists O where
  ring d := clean ((allContacts O ++ raw d).filter fun c => decide (disk c = d))
  nodup _ := clean_nodup _
  belongs d c := by simp [clean_mem,contact_mem c]

private theorem clean_self {A} [DecidableEq A] {xs : List A} (nd : xs.Nodup) :
    clean xs = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h := List.nodup_cons.mp nd
    simp [clean,h.1,ih h.2]

private theorem clean_covered {A} [DecidableEq A] (xs ys : List A) (all : ∀ a ∈ xs, a ∈ ys) :
    clean (xs++ys) = clean ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have mem : a ∈ xs++ys := List.mem_append_right _ (all a (by simp))
    simp [clean,mem,ih (fun x hx => all x (by simp [hx]))]

theorem fromRaw_exact {n O} (L : @DiskLists n O) (d : Vertex n) :
    (fromRaw O L.ring).ring d = L.ring d := by
  unfold fromRaw
  simp only [List.filter_append]
  have kept : (L.ring d).filter (fun c => decide (disk c = d)) = L.ring d :=
    List.filter_eq_self.mpr (fun c h => by simpa using (L.belongs _ _).mp h)
  rw [kept,clean_covered,clean_self (L.nodup d)]
  intro c h
  exact (L.belongs d c).mpr (by simpa using (List.mem_filter.mp h).2)

end DiskLists

instance {V} [DecidableEq V] {D : V → V → Prop} [DecidableRel D] (r : V) :
    DecidableRel (CutArc D r) := fun x y => by
  cases x with
  | outgoing u =>
    cases y with
    | incoming v =>
      exact decidable_of_iff (D u v) ⟨CutArc.old,fun e => by cases e; assumption⟩
    | outgoing v => exact isFalse (fun e => by cases e)
  | incoming u =>
    cases y with
    | incoming v => exact isFalse (fun e => by cases e)
    | outgoing v =>
      apply decidable_of_iff (u = v ∧ u ≠ r)
      constructor
      · rintro ⟨rfl,ne⟩; exact .bridge ne
      · intro e; cases e with | bridge h => exact ⟨rfl,h⟩

instance {n D} [dec : DecidableRel (α := Main n) D] : DecidableRel (numberedCut D) :=
  fun _ _ => inferInstanceAs (Decidable (CutArc _ _ _ _))

/-- A finite directed graph produces an unselected pin diagram. Arc options
are enumerated, and the supplied clockwise incidence lists are converted
to executable successor maps. The theorem does not require the input to be
planar; planarity becomes important when placing this diagram in a strip. -/
theorem source_cycle_iff_explicit_wiring {n} (D : Main n → Main n → Prop) [DecidableRel D]
    (side : Fin (2*n+1) → Fin (2*n+1) → Bool)
    (raw : Vertex (2*n+1) → List (Contact (optionsOf (numberedCut D) side))) :
    HamiltonianCycle D 0 ↔ ∃ s, ∀ p, WiredReach
      (DiskLists.fromRaw (optionsOf (numberedCut D) side) raw).order s p :=
  source_cycle_iff_wired_pins D _ (listed_options _ _) _

end DiceReduction.Graph