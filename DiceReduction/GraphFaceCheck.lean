import DiceReduction.GraphBoardLanguage
import DiceReduction.PlesnikPatchData

namespace DiceReduction.Graph
open Plesnik.PortGraphs.DiskData

/-- Finite face certificate for the original graph. At each outgoing
slot we record the face of its outgoing dart and that of its incoming mate. -/
structure FaceTable (n f : Nat) where
  first : Vector (Fin f × Fin f) n
  extra : Vector (Fin f × Fin f) n

def FaceTable.pair (a : FaceTable n f) (T : AdjacencyTables n) (u v : Fin n) : Fin f × Fin f :=
  if v=T.outgoing[u.val].first then a.first[u.val] else a.extra[u.val]

def FaceTable.label (a : FaceTable n f) (T : AdjacencyTables n) : SourceDart (Fin n) → Fin f
  | .outgoing u v => (a.pair T u v).1 | .incoming u v => (a.pair T u v).2

def FaceTable.check (a : FaceTable (n+1) f) (T : AdjacencyTables (n+1)) : Bool :=
  let I := T.incidence
  let face := a.label T
  ((List.finRange (n+1)).all fun v => cycleB face (fun d=>face d.mate) (sourceRing I v)) &&
  ((List.finRange f).all fun x => (sourceEdges I).any fun e =>
    decide (face (.outgoing e.1 e.2)=x ∨ face (.incoming e.1 e.2)=x)) &&
  decide (f+(n+1)=(sourceEdges I).length+2)

def FaceTable.dcel {a : FaceTable (n+1) f} {T : AdjacencyTables (n+1)}
    (valid : a.check T=true) : SourceDCEL T.incidence (Fin f) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨rotations,witnesses⟩,euler⟩ := valid
  refine ⟨a.label T,List.finRange f,fin_unique _,fun v=>cycle_sound _ _ _ (rotations v
    (List.mem_ofFn.mpr ⟨v,rfl⟩)),?_,?_,by simpa using euler⟩
  · intro e _
    exact ⟨List.mem_ofFn.mpr ⟨_,rfl⟩,List.mem_ofFn.mpr ⟨_,rfl⟩⟩
  · intro x hx
    obtain ⟨e,he,hit⟩ := List.any_eq_true.mp (witnesses x hx)
    exact ⟨e,he,of_decide_eq_true hit⟩

end DiceReduction.Graph

