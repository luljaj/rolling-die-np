import DiceReduction.GraphFaceCheck
import DiceReduction.PlesnikSize

namespace DiceReduction.Plesnik.EmptyBoard
open Graph Layout Plane.Machine Verifier Encoding

/-- Integration case with zero clauses and zero original variables. The
mandatory spare variable gives a 12-vertex planar digraph. -/
def formula : Formula 0 := []
def outPorts : Vector (Ports (Fin 12)) 12 :=
  #v[⟨4,some 1,by decide⟩,.single 2,⟨11,some 3,by decide⟩,.single 0,.single 8,⟨6,some 4,by decide⟩,.single 10,⟨1,some 6,by decide⟩,⟨3,some 9,by decide⟩,.single 5,⟨9,some 11,by decide⟩,.single 7]
def inPorts : Vector (Ports (Fin 12)) 12 :=
  #v[.single 3,⟨0,some 7,by decide⟩,.single 1,⟨2,some 8,by decide⟩,⟨5,some 0,by decide⟩,.single 9,⟨7,some 5,by decide⟩,.single 11,.single 4,⟨8,some 10,by decide⟩,.single 6,⟨10,some 2,by decide⟩]
def tables : AdjacencyTables 12 := ⟨outPorts,inPorts,by decide⟩
def faceTable : FaceTable 12 8 where
  first := #v[(0,1),(3,2),(3,4),(0,2),(0,5),(6,1),(6,7),(3,1),(0,4),(6,5),(6,4),(3,7)]
  extra := #v[(1,2),(3,2),(4,2),(0,2),(0,5),(1,5),(6,7),(1,7),(4,5),(6,5),(4,7),(3,7)]

theorem valid : faceTable.check tables=true := by decide

theorem graph_agrees (u v : Fin 12) : tables.incidence.relation u v ↔ (numberedGraph formula).adj u v := by
  have all : ∀ (u v : Fin 12), v∈(tables.outgoing[u.val]).list ↔
      ∃ b : Bool, (numberedGraph formula).enabled u b=true ∧ (numberedGraph formula).dest u b=v := by decide
  exact all u v

theorem cycle : HamiltonianCycle tables.incidence.relation 0 := by
  have sat : ∃ v, satisfies v formula := ⟨fun _=>false,by simp [formula,satisfies]⟩
  have h := (numbered_hamiltonian formula).mpr sat
  have root : (numberedGraph formula).root=(0 : Fin 12) := by decide
  rw [root] at h
  have same : tables.incidence.relation=(numberedGraph formula).adj :=
    funext fun u=>funext fun v=>propext (graph_agrees u v)
  rwa [same]

/-- The very same binary output of the table-to-board machine accepts.
The graph is the result of the full routed formula construction above. -/
theorem binary_board :
    ∃ board t, t≤sourceTableClock 11 ∧
      Executes sourceStep (.building (.run (sourceRowsP tables) .nil)) t (some (input board)) ∧
      Encoding.language (input board) ∧
      ∀ p : InitialFaces, ∀ s : p.standard,
        markedLanguage p true (input (p.board s board)) := by
  obtain ⟨b,t,bound,run,free,start⟩ := (FaceTable.dcel valid).reduce_bits tables
  exact ⟨b,t,bound,run,free.mpr cycle,fun p s=>(start p s true).mpr cycle⟩

end DiceReduction.Plesnik.EmptyBoard

