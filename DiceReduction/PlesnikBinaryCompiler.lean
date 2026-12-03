import DiceReduction.PlesnikArcWitnesses
import DiceReduction.PlesnikSize

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation Plane Strip Printer Encoding Verifier

/-- Execute the board compiler on the two ordered adjacency tables. All face
certificates are erased; the program only needs the cyclic neighbor orders. -/
def rowBoard {k : Nat} (I : Incidence k) : Option Board :=
  match k,I with
  | 0,_ => none
  | _+1,J => (compileDisks (exterior J.cut.fan.lists.order) (boxes J.cut.small)).bind
      (fun cmds=>compileBoard (cmds.flatMap Macro.events))

def rowBits {k : Nat} (I : Incidence k) : Bits := ((rowBoard I).map input).getD []

def cellBound (k : Nat) :=
  let size := 32*(3*(2*k+1)+1)
  (13+20*(size*(7+2*size))) * (6+2*size)

theorem rowBoard_correct (I : Incidence k) (root : Fin k) (zero : root.val=0) (plane : HasPlaneRows I) :
    ∃ b, rowBoard I=some b ∧ b.digits.length≤cellBound (k-1) ∧
      (Encoding.language (input b) ↔ HamiltonianCycle I.relation root) ∧
      ∀ p : InitialFaces, ∀ h : p.standard, ∀ fixed : Bool,
        markedLanguage p fixed (input (p.board h b)) ↔ HamiltonianCycle I.relation root := by
  cases k with
  | zero => exact Fin.elim0 root
  | succ k =>
    obtain ⟨f,⟨cert⟩⟩ := plane
    obtain ⟨cmds,b,laid,printed,free,fixed,area⟩ := cert.board
    have zr : root=0 := Fin.ext zero
    subst root
    refine ⟨b,?_,area,?_,?_⟩
    · simp [rowBoard,laid,printed]
    · simpa [Encoding.language] using free
    · intro p h flag
      cases flag with
      | false =>
        rw [free_language]
        simp only [readBoard_input,Option.some.injEq,exists_eq_left']
        exact (exists_congr (fun vs=>marked_route_iff p h b vs)).trans free
      | true => simpa [fixed_language] using fixed p h

/-- The finite cut test and bounded search for each outgoing dart determine
the adjacency tables. This value can be evaluated independently of an
existence proof for a board. -/
def arrowIncidence [DecidableEq D] {R : Rotation.Map D K} (F : Formula n)
    (w : ArcWitnesses R (Degree.incidence F (fun _=>false) (fun _=>false)))
    (sphere : Sphere R) (cubic : CubicRows R.rings) :=
  let root := (numberedGraph F).root
  let u := w.cubicRows root sphere cubic (numbered_triples F)
  Degree.incidence F u.flips u.flips

theorem flipped_base (F : Formula n) (f : Fin (numbering F).size→Bool) :
    flipFans (Degree.incidence F (fun _=>false) (fun _=>false)) f=Degree.incidence F f f := by
  have plain (p : Ports (Fin (numbering F).size)) : Degree.orient p false=p := by
    obtain ⟨a,e,ne⟩ := p;cases e <;> rfl
  simp only [flipFans,Degree.incidence,plain]

theorem arrowIncidence_plane [DecidableEq D] {R : Rotation.Map D K} (F : Formula n)
    (w : ArcWitnesses R (Degree.incidence F (fun _=>false) (fun _=>false)))
    (sphere : Sphere R) (cubic : CubicRows R.rings) :
    HasPlaneRows (arrowIncidence F w sphere cubic) := by
  let u := w.cubicRows (numberedGraph F).root sphere cubic (numbered_triples F)
  rw [arrowIncidence,←flipped_base]
  exact u.plane (numberedGraph F).root cubic sphere

theorem bits_from_arrows [DecidableEq D] {R : Rotation.Map D K} (F : Formula n)
    (w : ArcWitnesses R (Degree.incidence F (fun _=>false) (fun _=>false)))
    (sphere : Sphere R) (cubic : CubicRows R.rings) :
    let J := arrowIncidence F w sphere cubic
    ∃ b, rowBoard J=some b ∧ b.digits.length≤cellBound ((numbering F).size-1) ∧
      (Encoding.language (rowBits J) ↔ ∃ a,satisfies a F) ∧
      ∀ p : InitialFaces, ∀ h : p.standard, ∀ fixed : Bool,
        markedLanguage p fixed (input (p.board h b)) ↔ ∃ a,satisfies a F := by
  let J := arrowIncidence F w sphere cubic
  obtain ⟨b,compiled,bound,free,marked⟩ := rowBoard_correct J (numberedGraph F).root (numbered_root F)
    (arrowIncidence_plane F w sphere cubic)
  have rel : J.relation=(numberedGraph F).adj := funext fun u=>funext fun v=>
    propext (Degree.incidence_mem F _ _ u v)
  rw [rel] at free marked
  dsimp only
  refine ⟨b,compiled,bound,?_,fun p h flag=>(marked p h flag).trans (numbered_hamiltonian F)⟩
  exact (show rowBits J=input b from by simp [rowBits,compiled]) ▸ free.trans (numbered_hamiltonian F)

end DiceReduction.Plesnik.Layout
