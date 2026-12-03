import Std

namespace DiceReduction.Plane

/-- A matching on a boundary list is planar precisely when endpoints of
two chords never alternate in the cyclic order, cut anywhere to a list. -/
def Noncrossing {A} (mate : A → A) (xs : List A) : Prop :=
  ∀ a b, ¬ [a,b,mate a,mate b].Sublist xs

structure Matching {A} (mate : A → A) (xs : List A) : Prop where
  distinct : xs.Nodup
  closed : ∀ a ∈ xs, mate a ∈ xs
  inverse : ∀ a ∈ xs, mate (mate a) = a
  proper : ∀ a ∈ xs, mate a ≠ a
  planar : Noncrossing mate xs

private theorem restrict {A m xs ys} (h : @Matching A m xs)
    (sub : ys.Sublist xs) (closed : ∀ a ∈ ys, m a ∈ ys) : Matching m ys where
  distinct := h.distinct.sublist sub
  closed := closed
  inverse a ha := h.inverse a (sub.subset ha)
  proper a ha := h.proper a (sub.subset ha)
  planar a b cross := h.planar a b (cross.trans sub)

private theorem split_matching {A m a} {xs ys : List A}
    (h : Matching m (a::(xs ++ (m a)::ys))) : Matching m xs ∧ Matching m ys := by
  have full := h.distinct
  have rest := (List.nodup_cons.mp full)
  have xx : xs.Sublist (a::(xs ++ (m a)::ys)) := (List.sublist_append_left ..).cons _
  have yy : ys.Sublist (a::(xs ++ (m a)::ys)) :=
    (List.sublist_append_of_sublist_right (List.sublist_cons_self (m a) ys)).cons _
  have first : a ∈ a::(xs ++ (m a)::ys) := by simp
  have invol := h.inverse a first
  have excluded (b) (hb : b ∈ xs ∨ b ∈ ys) : m b ≠ a ∧ m b ≠ m a := by
    have hb' : b ∈ a::(xs ++ (m a)::ys) := hb.elim (fun h => xx.subset h) (fun h => yy.subset h)
    have notRoot : b ≠ a := by
      intro e; subst b
      exact rest.1 (by simp; rcases hb with v|v; exact Or.inl v; exact Or.inr (Or.inr v))
    have notMate : b ≠ m a := by
      intro e; subst b
      have pair := List.pairwise_append.mp rest.2
      rcases hb with v|v
      · exact pair.2.2 _ v _ (List.mem_cons_self) rfl
      · exact (List.nodup_cons.mp pair.2.1).1 v
    constructor
    · intro eqv; exact notMate ((h.inverse b hb').symm.trans (congrArg m eqv))
    · intro eqv; exact notRoot ((h.inverse b hb').symm.trans ((congrArg m eqv).trans invol))
  have noCross (b) (before : b ∈ xs) (afterEnd : m b ∈ ys) : False := by
    have one : [b].Sublist xs := List.singleton_sublist.mpr before
    have two : [m a,m b].Sublist (m a :: ys) :=
      (List.singleton_sublist.mpr afterEnd).cons₂ _
    exact h.planar a b ((one.append two).cons₂ _)
  constructor
  · apply restrict h xx
    intro b hb
    have known := h.closed b (xx.subset hb)
    have exclude := excluded b (Or.inl hb)
    simp only [List.mem_cons,List.mem_append] at known
    rcases known with eqv|contained|eqv|beyond
    · exact False.elim (exclude.1 eqv)
    · exact contained
    · exact False.elim (exclude.2 eqv)
    · exact False.elim (noCross b hb beyond)
  · apply restrict h yy
    intro b hb
    have known := h.closed b (yy.subset hb)
    have exclude := excluded b (Or.inr hb)
    simp only [List.mem_cons,List.mem_append] at known
    rcases known with eqv|inside|eqv|beyond
    · exact False.elim (exclude.1 eqv)
    · exact False.elim (noCross (m b) inside (by rwa [h.inverse b (yy.subset hb)]))
    · exact False.elim (exclude.2 eqv)
    · exact beyond

/-- Search for a mate in the current residual boundary, returning the two
pieces on either side; both recursive subproblems are strictly shorter. -/
def splitAtMate {A} [DecidableEq A] (target : A) : List A → Option (List A × List A)
  | [] => none
  | a::as => if a = target then some ([],as) else
      (splitAtMate target as).map (fun p => (a::p.1,p.2))

private theorem split_found {A} [DecidableEq A] (a : A) {xs : List A} (mem : a ∈ xs) :
    ∃ inside outside, splitAtMate a xs = some (inside,outside) ∧ xs = inside ++ a::outside := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    by_cases eqv : x = a
    · subst x; exact ⟨[],xs,by simp [splitAtMate],rfl⟩
    · obtain ⟨u,v,split,h⟩ := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eqv))
      exact ⟨x::u,v,by simp [splitAtMate,eqv,split],by simp [h]⟩

/-- Eliminate the substring of boundary starting at lane `offset`.
To pair its leftmost end, first close the nested interval, then cap
the exposed adjacent pair, then process its right-hand complement. -/
def capPositions {A} [DecidableEq A] (m : A → A) :
    Nat → Nat → List A → Option (List Nat)
  | _, _, [] => some []
  | 0, _, _::_ => none
  | fuel+1, offset, a::xs => do
      let (inside,outside) ← splitAtMate (m a) xs
      let first ← capPositions m fuel (offset+1) inside
      let last ← capPositions m fuel offset outside
      return first ++ offset::last

/-- A derivation records the exact chord pairs joined and the active lane
numbers at that moment. It only caps adjacent ends. -/
inductive CapPlan {A} (m : A → A) : Nat → List A → List Nat → Prop where
  | empty (o) : CapPlan m o [] []
  | nested {a xs ys o p q} :
      CapPlan m (o+1) xs p → CapPlan m o ys q →
      CapPlan m o (a::(xs ++ m a::ys)) (p ++ o::q)

theorem plane_caps_complete {A} [DecidableEq A] {m : A → A} {xs : List A}
    (h : Matching m xs) (off fuel : Nat) (enough : xs.length ≤ fuel) :
    ∃ p, capPositions m fuel off xs = some p ∧ CapPlan m off xs p := by
  induction fuel generalizing xs off with
  | zero =>
    have e : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs; exact ⟨[],rfl,.empty _⟩
  | succ f ih =>
    cases xs with
    | nil => exact ⟨[],rfl,.empty _⟩
    | cons a xs =>
      have tail : m a ∈ xs := (List.mem_cons.mp (h.closed a (by simp))).resolve_left
        (h.proper a (by simp))
      obtain ⟨u,v,split,hu⟩ := split_found (m a) tail
      subst xs
      obtain ⟨hl,hr⟩ := split_matching h
      simp at enough
      obtain ⟨p,hp,wp⟩ := ih hl (off+1) (by omega)
      obtain ⟨q,hq,wq⟩ := ih hr off (by omega)
      exact ⟨_,by simp [capPositions,split,hp,hq],.nested wp wq⟩

theorem cap_count {A m o xs p} (h : @CapPlan A m o xs p) : xs.length = 2*p.length := by
  induction h with
  | empty => rfl
  | nested _ _ il ir => simp; omega

end DiceReduction.Plane