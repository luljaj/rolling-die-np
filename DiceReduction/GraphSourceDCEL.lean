import DiceReduction.GraphPlaneSource

namespace DiceReduction.Graph
open Plane Strip Printer

/-- Both darts name the same directed arc u→v. The outgoing dart is at u;
the incoming dart is at v. -/
inductive SourceDart (V : Type) where
  | outgoing (u v : V)
  | incoming (u v : V)
deriving DecidableEq

def SourceDart.mate {V} : SourceDart V → SourceDart V
  | .outgoing u v => .incoming u v
  | .incoming u v => .outgoing u v

def sourceRing {n} (I : Incidence n) (v : Fin n) : List (SourceDart (Fin n)) :=
  (I.incoming v).list.map (fun u => .incoming u v) ++
  (I.outgoing v).list.map (fun w => .outgoing v w)

def sourceEdges {n} (I : Incidence n) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (I.outgoing i).list.map (fun j => (i,j))

theorem source_edge_count {n} (I : Incidence n) :
    (sourceEdges I).length = (arrows I.small).length := by
  have eqv (is : List (Fin n)) :
      (is.flatMap (fun i => (I.outgoing i).list.map (fun j => (i,j)))).length =
      (is.flatMap (tailArrows I.small)).length := by
    induction is with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.flatMap_cons,List.length_append,ih,List.length_map,Nat.add_right_cancel_iff]
      cases h : (I.outgoing i).extra <;> simp [tailArrows,Incidence.options,Ports.list,Ports.size,h]
  exact eqv _

theorem source_edge_mem {n} (I : Incidence n) (u v : Fin n) :
    (u,v) ∈ sourceEdges I ↔ I.relation u v := by
  simp [sourceEdges,fin_present,Incidence.relation]

theorem SideWalk.join {A B f g s mid t xs ys} (u : @SideWalk A B f g s xs mid)
    (v : SideWalk f g mid ys t) : SideWalk f g s (xs++ys) t := by
  induction u with | empty => exact v | step a _ ih => exact .step a (ih v)

theorem SideWalk.split {A B f g s t xs ys} (w : @SideWalk A B f g s (xs++ys) t) :
    ∃ mid, SideWalk f g s xs mid ∧ SideWalk f g mid ys t := by
  induction xs generalizing s with
  | nil => exact ⟨s,.empty _,w⟩
  | cons a xs ih =>
    obtain ⟨rfl,v⟩ := side_walk_cons.mp w
    obtain ⟨mid,pre,post⟩ := ih v
    exact ⟨mid,.step _ pre,post⟩

theorem SideCycle.rotate {A B f g xs ys} (w : @SideCycle A B f g (xs++ys)) : SideCycle f g (ys++xs) := by
  obtain ⟨p,u⟩ := w
  obtain ⟨q,first,last⟩ := u.split
  exact ⟨q,last.join first⟩

/-- A standard face-labelled directed-dart embedding. Moving to the
opposite dart crosses an arc. Reading successive darts clockwise at a
vertex is a closed walk in the dual. The edge count is taken directly
from the original adjacency lists. -/
structure SourceDCEL {n} (I : Incidence (n+1)) (B : Type) where
  face : SourceDart (Main n) → B
  faces : List B
  unique : faces.Nodup
  cycles : ∀ v, SideCycle face (fun d => face d.mate) (sourceRing I v)
  labels : ∀ e ∈ sourceEdges I, face (.outgoing e.1 e.2) ∈ faces ∧ face (.incoming e.1 e.2) ∈ faces
  attained : ∀ f ∈ faces, ∃ e ∈ sourceEdges I, face (.outgoing e.1 e.2)=f ∨ face (.incoming e.1 e.2)=f
  euler : faces.length+(n+1) = (sourceEdges I).length+2

namespace SourceDCEL

private theorem ring_corners {n I B} (R : @SourceDCEL n I B) (v) :
    let left := fun u w => R.face (.outgoing u w)
    let right := fun u w => R.face (.incoming u w)
    (left (I.incoming v).last v = left v (I.outgoing v).first) ∧
    (right v (I.outgoing v).last = right (I.incoming v).first v) ∧
    (∀ k, (I.incoming v).extra=some k → left (I.incoming v).first v = right k v) ∧
    (∀ k, (I.outgoing v).extra=some k → right v (I.outgoing v).first = left v k) := by
  have cycle := R.cycles v
  cases inc : (I.incoming v).extra <;> cases out : (I.outgoing v).extra <;>
    simp [sourceRing,Ports.list,Ports.last,inc,out,SourceDart.mate] at cycle ⊢ <;>
    (try simp only [and_assoc] at cycle ⊢) <;>
    (repeat' obtain ⟨_,cycle⟩ := cycle) <;> (repeat' apply And.intro) <;>
    first | assumption | exact Eq.symm (by assumption)

def sides {n I B} (R : @SourceDCEL n I B) : ArcSides I B where
  left u v := R.face (.outgoing u v)
  right u v := R.face (.incoming u v)
  inPair v k h := (R.ring_corners v).2.2.1 k h
  outPair v k h := (R.ring_corners v).2.2.2 k h

theorem sphere {n I B} (R : @SourceDCEL n I B) : ClosedSphere R.sides R.faces where
  corners v := ⟨(R.ring_corners v).1,(R.ring_corners v).2.1⟩
  unique := R.unique
  labels i j h := R.labels _ ((source_edge_mem _ _ _).mpr h)
  seen f h := by
    obtain ⟨⟨u,v⟩,edge,side⟩ := R.attained f h
    exact ⟨u,v,(source_edge_mem _ _ _).mp edge,side⟩
  euler := by simpa [source_edge_count] using R.euler

theorem board {n I B} [DecidableEq B] (R : @SourceDCEL n I B) :
    ∃ cmds board, compileDisks (exterior I.cut.fan.lists.order) (boxes I.cut.small) = some cmds ∧
      compileBoard (cmds.flatMap Macro.events) = some board ∧
      (Solvable board ↔ HamiltonianCycle I.relation 0) ∧
      (∀ p : InitialFaces, ∀ s : p.standard,
        (∃ tail, MarkedRoute p (p.board s board) (originVisit::tail)) ↔ HamiltonianCycle I.relation 0) ∧
      (let size := 32*(3*(2*n+1)+1)
       board.digits.length ≤ (13+20*(size*(7+2*size))) * (6+2*size)) :=
  plane_digraph_board I R.sides R.faces R.sphere

end SourceDCEL
end DiceReduction.Graph