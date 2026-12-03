import DiceReduction.GraphEuler
import DiceReduction.GraphBoard

namespace DiceReduction.Graph
open Plane Strip Printer

/-- The face list of the original plane source, before adding proxies,
marks, additional fingers, or smoothing boxes. Its Euler equation uses
only the source arcs and the n+1 source vertices. -/
structure SourceSphere {n O} {B : Type} {small F} (S : @SourceSides n O B small F) (faces : List B) : Prop where
  unique : faces.Nodup
  seen : ∀ f ∈ faces, ∃ e, S.left e = f ∨ S.right e = f
  euler : faces.length + (n+1) = (arrows small).length + 2

def bothSides {A B} (xs : List A) (ys : List B) : List (Sum A B) :=
  xs.map Sum.inl ++ ys.map Sum.inr

private theorem both_unique {A B} {xs : List A} {ys : List B} (ux : xs.Nodup) (uy : ys.Nodup) :
    (bothSides xs ys).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨ux.map _ (fun _ _ ne eqv => ne (Sum.inl.inj eqv)),
    uy.map _ (fun _ _ ne eqv => ne (Sum.inr.inj eqv)),?_⟩
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  simp

def expandedFaces {n O B} (F : @Fan n O) (faces : List B) :=
  bothSides (bothSides faces (doubles F)) (vertices n)

theorem new_faces_unique {n O B} (F : @Fan n O) (faces : List B) (nd : faces.Nodup) :
    (expandedFaces F faces).Nodup :=
  both_unique (both_unique nd ((fin_unique _).filter _)) (vertices_unique n)

theorem new_faces_seen {n O} {B : Type} {small F} (S : @SourceSides n O B small F) (faces : List B)
    (sphere : SourceSphere S faces) (base : B) (f) (present : f ∈ expandedFaces F faces) :
    ∃ p : Pin O, pinFace (S.front base) p = f := by
  rcases List.mem_append.mp present with old|diskFace
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp old
    rcases List.mem_append.mp hv with original|added
    · obtain ⟨label,member,rfl⟩ := List.mem_map.mp original
      obtain ⟨e,side|side⟩ := sphere.seen label member
      · exact ⟨.even (e.finger false),congrArg (fun z => Sum.inl (Sum.inl z)) side⟩
      · have prev := @face_previous n O (Sum B (Fin n)) F.lists (S.front base) (S.back base) (S.shells base) (e.finger true)
        exact ⟨.even (prevContact F.lists.order (e.finger true)),
          congrArg Sum.inl (prev.trans (congrArg Sum.inl side))⟩
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp added
      have active := (List.mem_filter.mp hj).2
      refine ⟨.even ((F.near j).finger true),?_⟩
      simp [pinFace,SourceSides.inner,F.nearTarget,active]
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp diskFace
    exact ⟨.odd (.mark v),rfl⟩

theorem lift_sphere {n O} {B : Type} {small F} (S : @SourceSides n O B small F) (faces : List B)
    (sphere : SourceSphere S faces) (base : B) {b bs} (splitBoxes : boxes small = b::bs) :
    Cellular (exterior F.lists.order) (pinFace (S.front base)) (expandedFaces F faces) b.pins bs := by
  have eqPins : (boxes small).flatMap Disk.pins = allEnds b.pins bs := by rw [splitBoxes]; rfl
  have all (p : Pin O) := eqPins ▸ all_pins_present small p
  have cycle {d} (mem : d ∈ b::bs) :=
    disk_face_cycles small F.lists (S.front base) (S.back base) (S.shells base)
      (fun _ => rfl) (S.tails base) (splitBoxes ▸ mem)
  refine ⟨eqPins ▸ all_pins_unique small,fun x _ => all _,fun x _ => exterior_twice _ x,
    ?_,b.size ▸ (by cases b.kind <;> decide),cycle (by simp),fun d hd => cycle (by simp [hd]),?_,?_⟩
  · intro x _; cases x <;> simp [exterior]
  · intro v hv
    obtain ⟨p,hp⟩ := new_faces_seen S faces sphere base v hv
    exact ⟨p,all _,hp⟩
  · have count := arrow_count small F
    have pins := box_pin_count small
    rw [eqPins] at pins
    have boxesCount := box_count small
    rw [splitBoxes,List.length_cons] at boxesCount
    have old := sphere.euler
    simp [expandedFaces,bothSides,vertices]
    omega

/-- Concrete board for any cut plane source of bounded degree. The
assumptions refer to the original arc fans and incident face labels;
the face certificate for the output and every strip operation are derived. -/
theorem embedded_source_board {n} {B : Type} [DecidableEq B] (D : Main n → Main n → Prop)
    (O : Options (2*n+1)) (listed : ListsArcs O (numberedCut D)) (small : Small O)
    (F : Fan O) (S : @SourceSides _ O B small F) (base : B) (faces : List B) (sphere : SourceSphere S faces) :
    ∃ cmds board, compileDisks (exterior F.lists.order) (boxes small) = some cmds ∧
      compileBoard (cmds.flatMap Macro.events) = some board ∧
      (Solvable board ↔ HamiltonianCycle D 0) ∧
      (∀ p : InitialFaces, ∀ s : p.standard,
        (∃ tail, MarkedRoute p (p.board s board) (originVisit::tail)) ↔ HamiltonianCycle D 0) ∧
      (let size := 32*(3*(2*n+1)+1)
       board.digits.length ≤ (13+20*(size*(7+2*size))) * (6+2*size)) := by
  have nonempty : boxes small ≠ [] := by
    intro impossible; have sz := box_count small; rw [impossible] at sz; simp at sz
  obtain ⟨b,bs,disks⟩ := List.exists_cons_of_ne_nil nonempty
  exact @source_cycle_iff_board n ((B ⊕ Fin (2*n+1)) ⊕ Vertex (2*n+1)) inferInstance D O listed small F.lists.order (pinFace (S.front base)) (expandedFaces F faces)
    (new_faces_unique F faces sphere.unique) b bs disks (lift_sphere S faces sphere base disks)

end DiceReduction.Graph