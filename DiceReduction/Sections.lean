import DiceReduction.NetworkShapes

namespace DiceReduction.Network
open DiceSwitch Printer

/-- A seam endpoint lies immediately above or below its named boundary,
    in the given lane, with its complete background die pose. -/
def Touches : Port → Visit → Prop
  | .endpoint b, v => v.square = (0,if b then 1 else 0)
  | .seam y x, v => v.square.2=x ∧ (v.square.1=y ∨ v.square.1+1=y) ∧
      pose v.orientation = bgPose (phase v.square.1) (phase x)

structure Aligned (p : PhysicalPiece) : Prop where
  first : ∀ v, p.visits.head?=some v → Touches p.wire.first v
  last : ∀ v, p.visits.getLast?=some v → Touches p.wire.last v

theorem touches_connect {name : Port} {a b : Visit} (ha : Touches name a) (hb : Touches name b)
    (different : a.square≠b.square) : LegalMove a b := by
  cases name with
  | endpoint e => exact (different (ha.trans hb.symm)).elim
  | seam y x =>
    obtain ⟨ax,ay,ap⟩ := ha
    obtain ⟨bx,by',bp⟩ := hb
    have move (u v : Visit) (uy : u.square.1+1=v.square.1) (ux : u.square.2=x) (vx : v.square.2=x)
        (up : pose u.orientation=bgPose (phase u.square.1) (phase x))
        (vp : pose v.orientation=bgPose (phase v.square.1) (phase x)) : LegalMove u v := by
      apply Or.inr; apply Or.inr; apply Or.inl
      refine ⟨⟨uy,ux.trans vx.symm⟩,?_⟩
      rw [up,vp]
      have phases : phase v.square.1=phase ((phase u.square.1).val+1) := by
        apply Fin.ext; dsimp [phase]; omega
      rw [phases]
      exact (by decide : ∀ (a b : Phase), south (bgPose a b)=bgPose (phase (a.val+1)) b) _ _
    have ny : a.square.1≠b.square.1 := fun e => different (Prod.ext e (ax.trans bx.symm))
    by_cases down : a.square.1+1=b.square.1
    · exact move a b down ax bx ap bp
    · exact legal_move_symm (move b a (by omega) bx ax bp ap)

/-- The wire order and the region's enumeration may differ from the natural
    order of physical templates. Their multiplicities must be identical. -/
structure Section (b : Board) (wires : List Wire) (region : List Square) where
  pieces : List PhysicalPiece
  shapes : (pieces.map PhysicalPiece.wire).Perm wires
  valid : ∀ p ∈ pieces, ValidStrand b p.visits
  partition : ((pieces.map PhysicalPiece.visits).flatten.map Visit.square).Perm region
  aligned : ∀ p ∈ pieces, Aligned p

def Section.append {b w₁ w₂ r₁ r₂} (s : Section b w₁ r₁) (t : Section b w₂ r₂) :
    Section b (w₁++w₂) (r₁++r₂) where
  pieces := s.pieces++t.pieces
  shapes := by simpa using s.shapes.append t.shapes
  valid := fun p h => (List.mem_append.mp h).elim (s.valid p) (t.valid p)
  partition := by simpa only [List.map_append,List.flatten_append] using s.partition.append t.partition
  aligned := fun p h => (List.mem_append.mp h).elim (s.aligned p) (t.aligned p)

theorem Section.uniqueOwnership {b wires region} (s : Section b wires region) (allSquares : region.Perm b.squares) :
    s.pieces.Nodup ∧ (∀ {p q}, p ∈ s.pieces → q ∈ s.pieces → p≠q →
      ∀ {u v}, u ∈ p.visits → v ∈ q.visits → u.square ≠ v.square) := by
  have whole := s.partition.trans allSquares
  have noDup := whole.nodup_iff.mpr b.squares_nodup
  have disjoint {p q} (hp : p∈s.pieces) (hq : q∈s.pieces) (ne : p≠q) {u v}
      (hu : u ∈ p.visits) (hv : v ∈ q.visits) : u.square ≠ v.square := by
    have nd : (s.pieces.flatMap (fun z => z.visits.map Visit.square)).Nodup := by
      simpa [List.map_flatten, List.flatMap_def,List.map_map,Function.comp_def] using noDup
    have pw := (List.pairwise_flatMap.mp nd).2
    have symm : ∀ p q : PhysicalPiece,
        (∀ a ∈ p.visits.map Visit.square, ∀ b ∈ q.visits.map Visit.square, a≠b) →
        (∀ b ∈ q.visits.map Visit.square, ∀ a ∈ p.visits.map Visit.square, b≠a) :=
      fun _ _ h _ hb _ ha => (h _ ha _ hb).symm
    let apart := fun a c : PhysicalPiece =>
      ∀ x ∈ a.visits.map Visit.square, ∀ y ∈ c.visits.map Visit.square, x≠y
    let separated := fun a c : PhysicalPiece => a≠c → apart a c
    have left : s.pieces.Pairwise separated := pw.imp (S:=separated) (fun h _ => h)
    have right : s.pieces.Pairwise (flip separated) := pw.imp (S:=flip separated) (fun h _ => symm _ _ h)
    have separate := List.Pairwise.forall_of_forall_of_flip (R:=separated)
      (fun t _ h => (h rfl).elim) left right hp hq ne
    have a : u.square∈p.visits.map Visit.square := List.mem_map.mpr ⟨_,hu,rfl⟩
    have b : v.square∈q.visits.map Visit.square := List.mem_map.mpr ⟨_,hv,rfl⟩
    exact separate _ a _ b
  have piecesND : s.pieces.Nodup := by
    have nd : (s.pieces.flatMap (fun z => z.visits.map Visit.square)).Nodup := by
      simpa [List.map_flatten,List.flatMap_def,List.map_map,Function.comp_def] using noDup
    apply (List.pairwise_flatMap.mp nd).2.imp_of_mem
    intro p q hp _ sep e
    subst q
    cases h : p.visits with
    | nil => exact (s.valid p hp).nonempty h
    | cons v tail =>
      have mem : v.square∈p.visits.map Visit.square := by simp [h]
      exact sep _ mem _ mem rfl
  exact ⟨piecesND, fun {_ _} hp hq ne {_ _} hu hv => disjoint hp hq ne hu hv⟩

theorem Section.solvable {b wires region} (s : Section b wires region) (allSquares : region.Perm b.squares)
    (one : OneCircuit wires) : Solvable b := by
  obtain ⟨order,hw,joins⟩ := one
  have whole := s.partition.trans allSquares
  obtain ⟨piecesND,disjoint⟩ := s.uniqueOwnership allSquares
  refine physical_of_one_circuit s.pieces s.valid whole piecesND ?_ ⟨order,hw.trans s.shapes.symm,joins⟩
  intro p hp q hq ne f g eq u v hu hv
  have ep := s.aligned p hp
  have eq' := s.aligned q hq
  have left : Touches (p.wire.stop f) u ∧ u∈p.visits := by
    cases f with
    | false => exact ⟨ep.last u hu,List.mem_of_getLast? hu⟩
    | true =>
      change p.visits.reverse.getLast?=some u at hu
      rw [List.getLast?_reverse] at hu
      exact ⟨ep.first u hu,List.mem_of_mem_head? hu⟩
  have right : Touches (q.wire.start g) v ∧ v∈q.visits := by
    cases g with
    | false => exact ⟨eq'.first v hv,List.mem_of_mem_head? hv⟩
    | true =>
      change q.visits.reverse.head?=some v at hv
      rw [List.head?_reverse] at hv
      exact ⟨eq'.last v hv,List.mem_of_getLast? hv⟩
  exact touches_connect (eq ▸ left.1) right.1 (disjoint hp hq ne left.2 right.2)

end DiceReduction.Network
