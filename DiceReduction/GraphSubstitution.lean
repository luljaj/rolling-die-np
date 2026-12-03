import DiceReduction.GraphSourceDCEL

namespace DiceReduction.Graph.Rotation
open DiceReduction.Graph

/-- Finite combinatorial embedding. Every dart names a separate incidence,
so self-loops, parallel edges and arbitrary vertex valence are allowed. -/
structure Map (D F : Type) where
  rings : List (List D)
  mate : D → D
  face : D → F
  faces : List F

structure Sphere {D F} (R : Map D F) : Prop where
  distinct : R.rings.flatten.Nodup
  complete : ∀ d, d ∈ R.rings.flatten
  inverse : ∀ d, R.mate (R.mate d) = d
  proper : ∀ d, R.mate d ≠ d
  cycles : ∀ xs ∈ R.rings, SideCycle R.face (fun d => R.face (R.mate d)) xs
  unique : R.faces.Nodup
  listed : ∀ d, R.face d ∈ R.faces
  attained : ∀ f ∈ R.faces, ∃ d, R.face d = f
  euler : 2*R.faces.length + 2*R.rings.length = R.rings.flatten.length + 4

/-- Patch rows store either a surviving outer port or a fresh internal dart.
A side of a patch dart is named by its outer sector's leading port, or
by a fresh interior face. The list of internal darts counts whole edges
twice. -/
structure Patch (D J K : Type) where
  rows : List (List (D ⊕ J))
  internal : List J
  mate : J → J
  front : D ⊕ J → D ⊕ K
  back : D ⊕ J → D ⊕ K
  faces : List K

/-- Local, independently checkable plane-disk conditions. At a port d,
the first side is labelled by d. The second side is labelled by the next
port clockwise. Internal edges exchange their two side labels. -/
structure Fills {D J K} (P : Patch D J K) (ports : List D) : Prop where
  layout : P.rows.flatten.Perm (ports.map Sum.inl ++ P.internal.map Sum.inr)
  uniqueDarts : P.internal.Nodup
  allInternal : ∀ j, j ∈ P.internal
  inverse : ∀ j, P.mate (P.mate j) = j
  proper : ∀ j, P.mate j ≠ j
  portFront : ∀ d ∈ ports, P.front (.inl d) = .inl d
  portBack : SideCycle (fun d => (Sum.inl d : D ⊕ K)) (fun d => P.back (.inl d)) ports
  paired : ∀ j, P.back (.inr j) = P.front (.inr (P.mate j))
  cycles : ∀ row ∈ P.rows, SideCycle P.front P.back row
  uniqueFaces : P.faces.Nodup
  listed : ∀ j k, P.front (.inr j) = .inr k → k ∈ P.faces
  attained : ∀ k ∈ P.faces, ∃ j, P.front (.inr j) = .inr k
  euler : 2*P.faces.length + 2*P.rows.length = P.internal.length + 2

def liftFaces {D F K} (R : Map D F) : D ⊕ K → F ⊕ K
  | .inl d => .inl (R.face d)
  | .inr k => .inr k

def splice {D F J K} (R : Map D F) (P : Patch D J K) (before after : List (List D)) :
    Map (D ⊕ J) (F ⊕ K) where
  rings := before.map (List.map Sum.inl) ++ P.rows ++ after.map (List.map Sum.inl)
  mate
    | .inl d => .inl (R.mate d)
    | .inr j => .inr (P.mate j)
  face
    | .inl d => .inl (R.face d)
    | .inr j => liftFaces R (P.front (.inr j))
  faces := bothSides R.faces P.faces

theorem map_walk {A B C E : Type} {f g : A → B} {f' g' : C → E} (lab : B→E) (dart : A→C)
    {s t xs} (w : SideWalk f g s xs t)
    (start : ∀ x∈xs, f' (dart x) = lab (f x)) (finish : ∀ x∈xs, g' (dart x) = lab (g x)) :
    SideWalk f' g' (lab s) (xs.map dart) (lab t) := by
  induction w with
  | empty => exact .empty _
  | step a _ ih =>
    have pre := start a (by simp)
    have post := finish a (by simp)
    rw [List.map_cons,← pre]
    apply SideWalk.step
    rw [post]
    exact ih (fun x h => start x (by simp [h])) (fun x h => finish x (by simp [h]))

theorem map_cycle {A B C E : Type} {f g : A → B} {f' g' : C→E} (lab : B→E) (dart : A→C)
    {xs} (w : SideCycle f g xs)
    (start : ∀ x∈xs, f' (dart x)=lab (f x)) (finish : ∀ x∈xs, g' (dart x)=lab (g x)) :
    SideCycle f' g' (xs.map dart) := by
  obtain ⟨t,h⟩ := w
  exact ⟨_,map_walk lab dart h start finish⟩

theorem same_cyclic_successor {A B C : Type} {f g : A→B} {f' g' : A→C} {xs}
    (w : SideCycle f g xs) (v : SideCycle f' g' xs) (lab : B→C)
    (pre : ∀ x∈xs, lab (f x)=f' x) {x} (hx : x∈xs) : lab (g x)=g' x := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  have a := w.atIndex i hi
  have b := v.atIndex i hi
  exact (congrArg lab a).trans ((pre _ (List.getElem_mem _)).trans b.symm)

theorem mapped_flatten {A D} (f : A→D) (rows : List (List A)) :
    (rows.map (List.map f)).flatten = rows.flatten.map f := by
  induction rows with | nil => rfl | cons row rows ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]

private theorem splice_layout {D F J K} (R : Map D F) (P : Patch D J K) {before ports after}
    (atRing : R.rings = before ++ ports::after) (h : Fills P ports) :
    (splice R P before after).rings.flatten.Perm
      (R.rings.flatten.map Sum.inl ++ P.internal.map Sum.inr) := by
  simp only [splice,List.flatten_append,mapped_flatten,atRing,List.flatten_cons,List.map_append]
  have insert := (h.layout.append_left (List.map Sum.inl before.flatten)).append_right
    (List.map (Sum.inl (β:=J)) after.flatten)
  exact insert.trans (by
    simp only [List.append_assoc]
    apply List.Perm.append_left
    apply List.Perm.append_left
    exact List.perm_append_comm)

theorem sum_nodup {A B} {as : List A} {bs : List B} (a : as.Nodup) (b : bs.Nodup) :
    (bothSides as bs).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨a.map _ (fun _ _ h e => h (Sum.inl.inj e)),b.map _ (fun _ _ h e => h (Sum.inr.inj e)),?_⟩
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  simp

/-- Replace one vertex of a sphere rotation system by a plane disk patch.
Every global dart successor is specified by the resulting ordered lists.
The old exterior darts and faces survive unchanged. -/
theorem splice_sphere {D F J K} (R : Map D F) (P : Patch D J K) {before ports after}
    (old : Sphere R) (atRing : R.rings=before++ports::after) (patch : Fills P ports) :
    Sphere (splice R P before after) := by
  let R' := splice R P before after
  have perm := splice_layout R P atRing patch
  have ring := old.cycles ports (by simp [atRing])
  have portBack {d : D} (mem : d∈ports) :
      liftFaces R (P.back (.inl d)) = (Sum.inl (R.face (R.mate d)) : F⊕K) := by
    have oldCycle := map_cycle (fun f => (Sum.inl f : F⊕K)) id ring
      (f':=fun u => .inl (R.face u)) (g':=fun u => .inl (R.face (R.mate u)))
      (fun _ _ => rfl) (fun _ _ => rfl)
    simp only [List.map_id_fun] at oldCycle
    exact same_cyclic_successor patch.portBack oldCycle (liftFaces R) (fun _ _ => rfl) mem
  have first {u} (mem : u ∈ P.rows.flatten) : R'.face u = liftFaces R (P.front u) := by
    cases u with
    | inl d =>
      have slot := patch.layout.mem_iff.mp mem
      have port : d ∈ ports := by simpa using slot
      rw [patch.portFront d port]; rfl
    | inr j => rfl
  have last {u} (mem : u∈P.rows.flatten) : R'.face (R'.mate u) = liftFaces R (P.back u) := by
    cases u with
    | inl d =>
      have slot := patch.layout.mem_iff.mp mem
      exact (portBack (by simpa using slot)).symm
    | inr j => rw [patch.paired]; rfl
  refine ⟨perm.symm.nodup (sum_nodup old.distinct patch.uniqueDarts),?_,?_,?_,?_,
    sum_nodup old.unique patch.uniqueFaces,?_,?_,?_⟩
  · intro d; apply perm.mem_iff.mpr
    cases d with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a,old.complete a,rfl⟩)
    | inr j => exact List.mem_append_right _ (List.mem_map.mpr ⟨j,patch.allInternal j,rfl⟩)
  · intro d; cases d with | inl a => simp [splice,old.inverse] | inr j => simp [splice,patch.inverse]
  · intro d; cases d with | inl a => simp [splice,old.proper] | inr j => simp [splice,patch.proper]
  · intro xs mem
    have oldRow {x} (h : x∈R.rings) : SideCycle R'.face (fun d=>R'.face (R'.mate d))
        (x.map Sum.inl) :=
      map_cycle Sum.inl Sum.inl (old.cycles x h) (fun _ _ => rfl) (fun _ _ => rfl)
    rcases List.mem_append.mp mem with pre|post
    · rcases List.mem_append.mp pre with pre|newRow
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp pre; exact oldRow (by simp [atRing,hv])
      · have all (x) (h : x∈xs) : x∈P.rows.flatten := List.mem_flatten.mpr ⟨xs,newRow,h⟩
        have walk := map_cycle (liftFaces R) id (patch.cycles xs newRow)
          (f':=R'.face) (g':=fun d=>R'.face (R'.mate d))
          (fun d hd => first (all d hd)) (fun d hd => last (all d hd))
        simpa [R'] using walk
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp post; exact oldRow (by simp [atRing,hv])
  · intro d
    cases d with
    | inl a => simp [splice,bothSides,old.listed a]
    | inr j =>
      cases h : P.front (.inr j) with
      | inl a => simp [splice,liftFaces,h,bothSides,old.listed a]
      | inr k => simp [splice,liftFaces,h,bothSides,patch.listed j k h]
  · intro f hf
    rcases List.mem_append.mp hf with retained|fresh
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp retained
      obtain ⟨d,hd⟩ := old.attained v hv
      exact ⟨.inl d,congrArg Sum.inl hd⟩
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp fresh
      obtain ⟨j,hj⟩ := patch.attained k hk
      exact ⟨.inr j,by simp [splice,liftFaces,hj]⟩
  · have darts := perm.length_eq
    simp only [List.length_append,List.length_map] at darts
    have edge := old.euler
    have disk := patch.euler
    have diskCount : R.rings.length = before.length + (after.length + 1) := by simp [atRing]
    rw [diskCount] at edge
    simp only [splice,bothSides,List.length_append,List.length_map] at darts ⊢
    omega

end DiceReduction.Graph.Rotation