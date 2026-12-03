import DiceReduction.GraphCutFaces

namespace DiceReduction.Graph
open Plane Strip Printer

theorem cut_arc_count {n} (I : Incidence (n+1)) :
    (arrows I.cut.small).length = (arrows I.small).length + n := by
  have nontrivial (j) :
      j∈doubles I.cut.fan ↔ j∈(doubles I.fan).map oldHead := by
    obtain ⟨t,rfl⟩ : ∃ t, headNum t=j := ⟨_,head_number j⟩
    cases t with
    | inl v =>
      have filterOld : v∈doubles I.fan ↔ (I.incoming v).extra.isSome=true := by
        simp [doubles,fin_present,Incidence.fan]
      have filterCut : headNum (Sum.inl v)∈doubles I.cut.fan ↔ (I.incoming v).extra.isSome=true := by
        simp [doubles,fin_present,Incidence.fan,Incidence.cut,Incidence.cutInAt,Ports.map]
      rw [filterCut,List.mem_map]
      constructor
      · intro h; exact ⟨v,filterOld.mpr h,rfl⟩
      · rintro ⟨w,hw,eqv⟩; exact filterOld.mp (oldHead_inj eqv ▸ hw)
    | inr k =>
      have never : ∀ v : Main n, oldHead v ≠ headNum (Sum.inr k) := by
        intro v e; have contradiction := congrArg headTag e; simp [oldHead] at contradiction
      simp [doubles,fin_present,Incidence.fan,Incidence.cut,Incidence.cutInAt,Ports.single,never]
  have ndCut : (doubles I.cut.fan).Nodup := (fin_unique _).filter _
  have ndOld : ((doubles I.fan).map oldHead).Nodup :=
    ((fin_unique _).filter _).map _ (fun _ _ ne eqv => ne (oldHead_inj eqv))
  have same := Nat.le_antisymm (finite_bound ndCut (fun j h => (nontrivial j).mp h))
    (finite_bound ndOld (fun j h => (nontrivial j).mpr h))
  simp only [List.length_map] at same
  rw [arrow_count I.cut.small I.cut.fan,arrow_count I.small I.fan,same]
  omega

/-- A finite combinatorial sphere embedding on the uncut source. Give a
distinct list of faces, list every side of every arc in it, attain every
listed face, and count the *original* vertices and arcs in Euler's formula.
The original arc rotations are the supplied clockwise incoming/outgoing fans. -/
structure ClosedSphere {n I B} (S : @ArcSides (n+1) I B) (faces : List B) : Prop where
  corners : ClosedCorners S
  unique : faces.Nodup
  labels : ∀ i j, I.relation i j → S.left i j∈faces ∧ S.right i j∈faces
  seen : ∀ f∈faces, ∃ i j, I.relation i j ∧ (S.left i j=f ∨ S.right i j=f)
  euler : faces.length + (n+1) = (arrows I.small).length + 2

theorem cut_sphere {n I B} [DecidableEq B] (S : @ArcSides (n+1) I B) (faces : List B)
    (H : ClosedSphere S faces) :
    SourceSphere (S.cut.toSource (S.cut_corners H.corners)) (faces.erase (S.afterOut 0)) := by
  have last (p : Ports (Main n)) : p.last ∈ p.list := by cases h : p.extra <;> simp [Ports.last,Ports.list,h]
  have rootFace := (H.labels 0 _ (last (I.outgoing 0))).2
  change S.afterOut 0 ∈ faces at rootFace
  refine ⟨H.unique.sublist (List.erase_sublist ..),?_,?_⟩
  · intro f hf
    have keep : f≠S.afterOut 0 := by
      intro e; subst f; exact (List.Nodup.not_mem_erase H.unique) hf
    have old := List.mem_of_mem_erase hf
    obtain ⟨i,j,edge,side⟩ := H.seen _ old
    let e := I.cut.arrow (oldTail i) (oldHead j)
    have mem : (oldHead j) ∈ (I.cut.outgoing (oldTail i)).list := by
      simp only [oldTail,Incidence.cut,tail_cancel,Incidence.cutOutAt,Ports.map_list,List.mem_map]
      exact ⟨j,edge,rfl⟩
    have target : e.target=oldHead j := I.cut.arrow_target ((I.cut.arcs ..).mp mem)
    refine ⟨e,?_⟩
    change S.cut.left (oldTail i) e.target = f ∨ S.cut.right (oldTail i) e.target = f
    rw [target]
    rcases side with side|side
    · exact Or.inl (by simp [ArcSides.cut,cutLabel,oldTail,oldHead,side,ArcSides.merge,keep])
    · exact Or.inr (by simp [ArcSides.cut,cutLabel,oldTail,oldHead,side,ArcSides.merge,keep])
  · have old := H.euler
    have pos := List.length_pos_of_mem rootFace
    rw [cut_arc_count,List.length_erase_of_mem rootFace]
    omega

/-- The actual uncut finite plane digraph is transformed uniformly to a
single rectangular board, with ordinary and fixed-start solvability both
equivalent to the source Hamiltonian-cycle decision. -/
theorem plane_digraph_board {n B} [DecidableEq B] (I : Incidence (n+1))
    (S : ArcSides I B) (faces : List B) (plane : ClosedSphere S faces) :
    ∃ cmds board, compileDisks (exterior I.cut.fan.lists.order) (boxes I.cut.small) = some cmds ∧
      compileBoard (cmds.flatMap Macro.events) = some board ∧
      (Solvable board ↔ HamiltonianCycle I.relation 0) ∧
      (∀ p : InitialFaces, ∀ s : p.standard,
        (∃ tail, MarkedRoute p (p.board s board) (originVisit::tail)) ↔ HamiltonianCycle I.relation 0) ∧
      (let size := 32*(3*(2*n+1)+1)
       board.digits.length ≤ (13+20*(size*(7+2*size))) * (6+2*size)) :=
  embedded_source_board I.relation I.cut.options I.cut_listed I.cut.small I.cut.fan
    (S.cut.toSource (S.cut_corners plane.corners)) (S.beforeOut 0) _
    (cut_sphere S faces plane)

end DiceReduction.Graph