import DiceReduction.Gluing

namespace DiceReduction.Network

/-- A seam ID names the line immediately above board row y and its column x.
    Both sides of the line use the same ID. The two physical ends can never
    join another fragment unless a second copy of their ID is supplied. -/
inductive Port where
  | seam (y x : Nat)
  | endpoint (second : Bool)
  deriving DecidableEq, Repr

structure Wire where
  first : Port
  last : Port
  deriving DecidableEq, Repr

def Wire.start (p : Wire) (flip : Bool) : Port := if flip then p.last else p.first
def Wire.stop (p : Wire) (flip : Bool) : Port := if flip then p.first else p.last

def FitsTogether (p q : Wire × Bool) : Prop := p.1.stop p.2 = q.1.start q.2

/-- One connected traversal after cutting the first cap. The circuit before
    cutting is recovered by adding one edge between the two distinguished
    ends. The witness refers only to port names, not poses or board cells. -/
def OneCircuit (wires : List Wire) : Prop :=
  ∃ walk : List (Wire × Bool), (walk.map Prod.fst).Perm wires ∧
    Consecutive FitsTogether walk

structure PhysicalPiece where
  wire : Wire
  visits : List Visit

def signedWire (p : PhysicalPiece × Bool) : Wire × Bool := (p.1.wire,p.2)
def signedVisits (p : PhysicalPiece × Bool) : List Visit × Bool := (p.1.visits,p.2)

private theorem liftPermutation {α β : Type} {f : α → β} {keys : List β}
    {items : List α} (permutation : keys.Perm (items.map f)) :
    ∃ ordered : List α, ordered.Perm items ∧ ordered.map f = keys := by
  induction keys generalizing items with
  | nil =>
    have length := permutation.length_eq
    have nil : items = [] := List.length_eq_zero_iff.mp (by simpa using length.symm)
    exact ⟨[], nil ▸ List.Perm.nil,rfl⟩
  | cons x xs ih =>
    have member := permutation.mem_iff.mp (List.mem_cons_self (a:=x) (l:=xs))
    obtain ⟨item,inside,rfl⟩ := List.mem_map.mp member
    obtain ⟨before,after,rfl⟩ := List.append_of_mem inside
    have rotate : (before ++ item :: after).Perm (item :: (before ++ after)) :=
      List.perm_middle
    have rest : xs.Perm ((before++after).map f) :=
      List.Perm.cons_inv (permutation.trans (rotate.map f))
    obtain ⟨more,hmore,rfl⟩ := ih rest
    exact ⟨item::more, (hmore.cons item).trans rotate.symm,rfl⟩

private theorem attachFlips (w : List (Wire × Bool)) (ordered : List PhysicalPiece)
    (agree : ordered.map PhysicalPiece.wire = w.map Prod.fst) :
    ∃ walk : List (PhysicalPiece × Bool), walk.map Prod.fst = ordered ∧ walk.map signedWire = w := by
  match w,ordered with
  | [], [] => exact ⟨[],rfl,rfl⟩
  | (id,dir)::rest, p::tail =>
    have h := List.cons.inj agree
    obtain ⟨more,first,last⟩ := attachFlips rest tail h.2
    exact ⟨(p,dir)::more,by simp [first],by simp [signedWire,h.1,last]⟩

/-- Composition needs only a physical roll at each matching pair of *distinct*
    fragments. The permutation square certificate ensures duplicates do not
    occur; the walk may reference each fragment in either direction. -/
theorem physical_of_one_circuit {b : Board} (pieces : List PhysicalPiece)
    (valid : ∀ p ∈ pieces, ValidStrand b p.visits)
    (partition : ((pieces.map PhysicalPiece.visits).flatten.map Visit.square).Perm b.squares)
    (distinct : pieces.Nodup)
    (connector : ∀ p ∈ pieces, ∀ q ∈ pieces, p≠q → ∀ f g,
      p.wire.stop f = q.wire.start g → Joins LegalMove (orient (p.visits,f)) (orient (q.visits,g)))
    (circuit : OneCircuit (pieces.map PhysicalPiece.wire)) : Solvable b := by
  obtain ⟨wires,hw,connections⟩ := circuit
  obtain ⟨ordered,hp,ids⟩ := liftPermutation hw
  obtain ⟨walk,first,last⟩ := attachFlips wires ordered ids
  let physical := walk.map signedVisits
  have allWalk : (walk.map Prod.fst).Perm pieces := first ▸ hp
  have perm : (physical.map Prod.fst).Perm (pieces.map PhysicalPiece.visits) := by
    simpa [physical,signedVisits,List.map_map,Function.comp_def] using allWalk.map PhysicalPiece.visits
  let rec lift (ws : List (PhysicalPiece × Bool)) (ok : Consecutive FitsTogether (ws.map signedWire))
      (members : ∀ p ∈ ws, p.1 ∈ pieces) (nd : (ws.map Prod.fst).Nodup) :
      Consecutive (Joins LegalMove) ((ws.map signedVisits).map orient) := by
    match ws with
    | [] | [_] => trivial
    | (p,f)::(q,g)::tail =>
      have distinctPair : p≠q := by
        have no := (List.nodup_cons.mp nd).1
        intro eq; subst q; exact no List.mem_cons_self
      exact ⟨connector p (members (p,f) (by simp)) q (members (q,g) (by simp)) distinctPair f g ok.1,
        lift ((q,g)::tail) ok.2 (fun t ht => members t (List.mem_cons_of_mem _ ht)) (List.nodup_cons.mp nd).2⟩
  have joins := lift walk (last ▸ connections) (fun p hp =>
    allWalk.mem_iff.mp (List.mem_map.mpr ⟨_,hp,rfl⟩)) (allWalk.nodup_iff.mpr distinct)
  refine ⟨_,glue_strands (pieces.map PhysicalPiece.visits) physical ?_ partition perm joins⟩
  intro xs h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact valid p hp

end DiceReduction.Network
