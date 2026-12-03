import DiceReduction.PlesnikIncidence
import DiceReduction.GraphBoardLanguage
import DiceReduction.GraphReadRotation

namespace DiceReduction.Plesnik.Layout
open Graph Encoding Verifier

/-- The two clockwise orientation choices per vertex completely specify
the graph used by the board machine. This condition asks only for the
face certificate on those rows. -/
def HasPlaneRows {k} (I : Incidence k) : Prop :=
  match k,I with
  | 0,_ => False
  | _+1,I => ∃ f,Nonempty (SourceDCEL I (Fin f))

/-- Number the faces in their listed order. The final unused index also
defines the face function on pairs of vertices which are not graph edges. -/
theorem hasPlaneRows_of_dcel {I : Incidence (k+1)} {A : Type} [DecidableEq A]
    (C : SourceDCEL I A) : HasPlaneRows I := by
  let number (v : A) : Fin (C.faces.length+1) :=
    ⟨C.faces.idxOf v,by
      by_cases h : v∈C.faces
      · exact Nat.lt.step (List.idxOf_lt_length h)
      · rw [List.idxOf_eq_length h];omega⟩
  have get {v : A} (h : v∈C.faces) : C.faces[C.faces.idxOf v]?=some v := by
    have find {vs : List A} (mem : v∈vs) : vs[vs.idxOf v]?=some v := by
      induction vs with
      | nil => contradiction
      | cons a vs ih =>
        by_cases eq : a=v
        · subst a;simp
        · simpa [List.idxOf_cons,beq_eq_false_iff_ne.mpr eq] using ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
    exact find h
  refine ⟨_,⟨⟨fun d=>number (C.face d),C.faces.map number,?_,?_,?_,?_,?_⟩⟩⟩
  · apply List.pairwise_map.mpr
    apply C.unique.imp_of_mem
    intro a b ha hb ne eq
    have ea := get ha
    have ix := congrArg Fin.val eq
    change C.faces.idxOf a=C.faces.idxOf b at ix
    rw [ix] at ea
    exact ne (Option.some.inj (ea.symm.trans (get hb)))
  · intro v
    simpa using Rotation.map_cycle number id (C.cycles v) (f':=fun d=>number (C.face d))
      (g':=fun d=>number (C.face d.mate)) (fun _ _=>rfl) (fun _ _=>rfl)
  · intro e he
    obtain ⟨a,b⟩ := C.labels e he
    exact ⟨List.mem_map.mpr ⟨_,a,rfl⟩,List.mem_map.mpr ⟨_,b,rfl⟩⟩
  · intro x hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
    obtain ⟨e,he,h⟩ := C.attained f hf
    exact ⟨e,he,h.imp (congrArg number) (congrArg number)⟩
  · simpa using C.euler

def tablesOf (I : Incidence k) : AdjacencyTables k where
  outgoing := Vector.ofFn I.outgoing
  incoming := Vector.ofFn I.incoming
  arcs i j := by simpa using I.arcs i j

theorem tablesOf_incidence (I : Incidence k) : (tablesOf I).incidence=I := by
  cases I; simp [tablesOf,AdjacencyTables.incidence]

private theorem build_of_plane {k} (I : Incidence k) (root : Fin k) (zero : root.val=0)
    (embedded : HasPlaneRows I) :
    ∃ b, (Encoding.language (input b) ↔ HamiltonianCycle I.relation root) ∧
      ∀ p : InitialFaces, ∀ s : p.standard, ∀ fixed : Bool,
        markedLanguage p fixed (input (p.board s b)) ↔ HamiltonianCycle I.relation root := by
  cases k with
  | zero => exact Fin.elim0 root
  | succ k =>
    obtain ⟨f,⟨faces⟩⟩ := embedded
    have r : SourceDCEL (tablesOf I).incidence (Fin f) := by rw [tablesOf_incidence];exact faces
    obtain ⟨b,_,_,_,free,marked⟩ := r.reduce_bits _
    rw [tablesOf_incidence] at free marked
    have atZero : root=0 := Fin.ext zero
    exact ⟨b,atZero ▸ free,atZero ▸ marked⟩

/-- Pointwise semantic composition with an explicit remaining obligation:
the numbered formula graph has the certified faces in this cyclic order. -/
theorem board_of_numbered_embedding (F : Formula n) (so si : Fin (numbering F).size→Bool)
    (embedded : HasPlaneRows (Degree.incidence F so si)) :
    ∃ b, (Encoding.language (input b) ↔ ∃ a, satisfies a F) ∧
      ∀ p : InitialFaces, ∀ s : p.standard, ∀ fixed : Bool,
        markedLanguage p fixed (input (p.board s b)) ↔ ∃ a,satisfies a F := by
  obtain ⟨b,free,marked⟩ := build_of_plane _ _ (numbered_root F) embedded
  have adj : (Degree.incidence F so si).relation=(numberedGraph F).adj :=
    funext fun u=>funext fun v=>propext (Degree.incidence_mem F so si u v)
  rw [adj] at free marked
  exact ⟨b,free.trans (numbered_hamiltonian F),fun p s fixed=>(marked p s fixed).trans (numbered_hamiltonian F)⟩

end DiceReduction.Plesnik.Layout
