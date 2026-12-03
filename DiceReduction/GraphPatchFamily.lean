import DiceReduction.GraphSubstitution

namespace DiceReduction.Graph.Rotation
open DiceReduction.Graph

def grouped {V : Type} {A : V→Type} (vs : List V) (items : ∀ v, List (A v)) : List (Sigma A) :=
  vs.flatMap (fun v => (items v).map (Sigma.mk v))

theorem tag_mem {V : Type} {A : V→Type} {vs : List V} {items : ∀ v, List (A v)} {v x}
    (hv : v∈vs) (hx : x∈items v) : Sigma.mk v x ∈ grouped vs items :=
  List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨x,hx,rfl⟩⟩

theorem untag_mem {V : Type} {A : V→Type} {vs : List V} {items : ∀ v, List (A v)} {v x}
    (found : Sigma.mk v x ∈ grouped vs items) : v∈vs ∧ x∈items v := by
  obtain ⟨w,present,h⟩ := List.mem_flatMap.mp found
  obtain ⟨y,hy,eqv⟩ := List.mem_map.mp h
  cases eqv
  exact ⟨present,hy⟩

theorem tag_unique {V : Type} {A : V→Type} (vs : List V) (items : ∀ v, List (A v))
    (unique : vs.Nodup) (rows : ∀ v, (items v).Nodup) : (grouped vs items).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro v hv
    apply (rows v).map
    intro a b ne eqv
    cases eqv; exact ne rfl
  · apply unique.imp
    intro v w ne a ha b hb eqv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    exact ne (congrArg Sigma.fst eqv)

/-- Old darts keep their name, new darts are tagged with the vertex
whose replacement introduced them. -/
def attach {V D : Type} {J : V→Type} (v : V) : D⊕J v → D⊕Sigma J
  | .inl d => .inl d
  | .inr j => .inr ⟨v,j⟩

def attachFace {V D F : Type} {K : V→Type} (R : Map D F) (v : V) : D⊕K v → F⊕Sigma K
  | .inl d => .inl (R.face d)
  | .inr k => .inr ⟨v,k⟩

def substitute {V D F : Type} {J K : V→Type} (R : Map D F) (vs : List V)
    (P : ∀ v, Patch D (J v) (K v)) :
    Map (D⊕Sigma J) (F⊕Sigma K) where
  rings := vs.flatMap (fun v => (P v).rows.map (List.map (attach v)))
  mate
    | .inl d => .inl (R.mate d)
    | .inr ⟨v,j⟩ => .inr ⟨v,(P v).mate j⟩
  face
    | .inl d => .inl (R.face d)
    | .inr ⟨v,j⟩ => attachFace R v ((P v).front (.inr j))
  faces := bothSides R.faces (grouped vs (fun v => (P v).faces))

private theorem family_layout {V D F : Type} {J K : V→Type} (R : Map D F) (vs : List V)
    (ports : V→List D) (P : ∀ v, Patch D (J v) (K v))
    (each : ∀ v, Fills (P v) (ports v)) :
    (substitute R vs P).rings.flatten.Perm
      ((vs.flatMap ports).map Sum.inl ++ (grouped vs (fun v => (P v).internal)).map Sum.inr) := by
  induction vs with
  | nil => exact .refl _
  | cons v vs ih =>
    have inside := ((each v).layout.map (attach v))
    let inn : List (D⊕Sigma J) := ((P v).internal.map (Sigma.mk v)).map Sum.inr
    have localPerm : ((P v).rows.map (List.map (attach v))).flatten.Perm
        ((ports v).map Sum.inl ++ inn) := by
      simpa only [mapped_flatten,inn,List.map_append,List.map_map,Function.comp_def,attach] using inside
    let more : List (D⊕Sigma J) := (grouped vs (fun w => (P w).internal)).map Sum.inr
    have lhs : ((P v).rows.map (List.map (attach v))).flatten ++ (substitute R vs P).rings.flatten =
        (substitute R (v::vs) P).rings.flatten := by simp [substitute]
    rw [←lhs]
    apply (localPerm.append ih).trans
    change ((ports v).map Sum.inl ++ inn ++ ((vs.flatMap ports).map Sum.inl ++ more)).Perm _
    have swap := (List.perm_append_comm (l₁:=inn) (l₂:=(vs.flatMap ports).map Sum.inl)).append_right more
    simpa [grouped,more,inn,List.append_assoc] using swap.append_left ((ports v).map Sum.inl)

private theorem family_euler {V D F : Type} {J K : V→Type} (R : Map D F) (vs : List V)
    (ports : V→List D) (P : ∀ v, Patch D (J v) (K v)) (each : ∀ v, Fills (P v) (ports v)) :
    2*(grouped vs (fun v => (P v).faces)).length + 2*(substitute R vs P).rings.length =
      (grouped vs (fun v => (P v).internal)).length + 2*vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have one := (each v).euler
    simp only [grouped,substitute,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at ih ⊢
    omega

def substituteFront {V D F : Type} {J K : V→Type} (R : Map D F) (vs : List V)
    (P : ∀ v, Patch D (J v) (K v)) (rest : List (List D)) : Map (D ⊕ Sigma J) (F ⊕ Sigma K) :=
  {substitute R vs P with rings := (substitute R vs P).rings ++ rest.map (List.map Sum.inl)}

/-- Replace a family of vertices and retain the remaining vertex rings. -/
theorem substitute_front_sphere {V D F : Type} {J K : V→Type} (R : Map D F) (vs : List V)
    (ports : V→List D) (P : ∀ v, Patch D (J v) (K v))
    (sphere : Sphere R) (vertices : vs.Nodup) (all : ∀ v, v∈vs)
    (rest : List (List D)) (rotations : R.rings=vs.map ports ++ rest) (each : ∀ v, Fills (P v) (ports v)) :
    Sphere (substituteFront R vs P rest) := by
  let R' := substituteFront R vs P rest
  have layout : R'.rings.flatten.Perm
      (R.rings.flatten.map Sum.inl ++ (grouped vs (fun v => (P v).internal)).map Sum.inr) := by
    simp only [R',substituteFront,List.flatten_append,mapped_flatten,rotations,List.map_append]
    have inside := family_layout R vs ports P each
    apply (inside.append_right _).trans
    simp only [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  have newCycles (v) (xs) (hx : xs∈(P v).rows) :
      SideCycle R'.face (fun d=>R'.face (R'.mate d)) (xs.map (attach v)) := by
    have ring := sphere.cycles (ports v) (rotations ▸ List.mem_append_left _ (List.mem_map.mpr ⟨v,all v,rfl⟩))
    have oldCW := map_cycle (fun f => (Sum.inl f : F⊕Sigma K)) id ring
      (f':=fun u => .inl (R.face u)) (g':=fun u => .inl (R.face (R.mate u)))
      (fun _ _ => rfl) (fun _ _ => rfl)
    simp only [List.map_id_fun] at oldCW
    have port {d : D} (mem : (Sum.inl d : D ⊕ J v)∈xs) : d∈ports v := by
      have present := (each v).layout.mem_iff.mp (List.mem_flatten.mpr ⟨xs,hx,mem⟩)
      simpa using present
    apply map_cycle (attachFace R v) (attach v) ((each v).cycles xs hx)
    · intro x hit
      cases x with
      | inl d => rw [(each v).portFront d (port hit)]; rfl
      | inr j => rfl
    · intro x hit
      cases x with
      | inl d => exact (same_cyclic_successor (each v).portBack oldCW (attachFace R v)
          (fun _ _ => rfl) (port hit)).symm
      | inr j => rw [(each v).paired]; rfl
  have internalUnique := tag_unique vs (fun v => (P v).internal) vertices (fun v => (each v).uniqueDarts)
  have faceUnique := tag_unique vs (fun v => (P v).faces) vertices (fun v => (each v).uniqueFaces)
  refine ⟨layout.symm.nodup (sum_nodup sphere.distinct internalUnique),?_,?_,?_,?_,
    sum_nodup sphere.unique faceUnique,?_,?_,?_⟩
  · intro d; apply layout.mem_iff.mpr
    cases d with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,sphere.complete a,rfl⟩)
    | inr x =>
      obtain ⟨v,j⟩ := x
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,tag_mem (all v) ((each v).allInternal j),rfl⟩)
  · intro d
    cases d with
    | inl a => simp [substituteFront,substitute,sphere.inverse]
    | inr x => obtain ⟨v,j⟩ := x; simp [substituteFront,substitute,(each v).inverse]
  · intro d
    cases d with
    | inl a => simp [substituteFront,substitute,sphere.proper]
    | inr x =>
      obtain ⟨v,j⟩ := x
      intro e
      have iden : Sigma.mk v ((P v).mate j) = Sigma.mk v j := Sum.inr.inj e
      exact (each v).proper j (eq_of_heq (Sigma.mk.inj iden).2)
  · intro row h
    rcases List.mem_append.mp h with inside|outside
    · obtain ⟨v,_,hit⟩ := List.mem_flatMap.mp inside
      obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hit
      exact newCycles v xs hx
    · obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp outside
      exact map_cycle Sum.inl Sum.inl (sphere.cycles xs (rotations ▸ List.mem_append_right _ hx))
        (fun _ _ => rfl) (fun _ _ => rfl)
  · intro d
    cases d with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,sphere.listed a,rfl⟩)
    | inr x =>
      obtain ⟨v,j⟩ := x
      cases side : (P v).front (.inr j) with
      | inl a =>
        change attachFace R v ((P v).front _)∈_
        rw [side]; exact List.mem_append_left _ (List.mem_map.mpr ⟨_,sphere.listed a,rfl⟩)
      | inr k =>
        change attachFace R v ((P v).front _)∈_; rw [side]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_,tag_mem (all v) ((each v).listed j k side),rfl⟩)
  · intro f h
    rcases List.mem_append.mp h with old|newFace
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp old
      obtain ⟨d,eqv⟩ := sphere.attained f hf
      exact ⟨.inl d,congrArg Sum.inl eqv⟩
    · obtain ⟨⟨v,k⟩,hm,rfl⟩ := List.mem_map.mp newFace
      obtain ⟨j,eqv⟩ := (each v).attained k (untag_mem hm).2
      exact ⟨.inr ⟨v,j⟩,by simp [substituteFront,substitute,eqv,attachFace]⟩
  · have size := layout.length_eq
    simp only [List.length_append,List.length_map] at size
    have old := sphere.euler
    have count : R.rings.length = vs.length+rest.length := by simp [rotations]
    rw [count] at old
    have patch := family_euler R vs ports P each
    rw [size]
    change 2*(bothSides R.faces (grouped vs (fun v => (P v).faces))).length + _ = _
    simp only [bothSides,List.length_append,List.length_map,substituteFront]
    omega

/-- Simultaneous substitution at every vertex, with vertex-tagged names
for the fresh faces and darts. -/
theorem substitute_sphere {V D F : Type} {J K : V→Type} (R : Map D F) (vs : List V)
    (ports : V→List D) (P : ∀ v, Patch D (J v) (K v))
    (sphere : Sphere R) (vertices : vs.Nodup) (all : ∀ v, v∈vs)
    (rotations : R.rings=vs.map ports) (each : ∀ v, Fills (P v) (ports v)) :
    Sphere (substitute R vs P) := by
  simpa [substituteFront] using substitute_front_sphere R vs ports P sphere vertices all []
    (by simpa using rotations) each

end DiceReduction.Graph.Rotation
