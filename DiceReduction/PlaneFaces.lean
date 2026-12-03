import DiceReduction.PlaneDual
import DiceReduction.PlaneEmit

namespace DiceReduction.Plane

def allEnds {A} (xs : List A) (todo : List (Disk A)) := xs ++ todo.flatMap Disk.pins

/-- A finite genus-zero rotation certificate. Each actual dart has an
incident face label. Going around a disk traces a closed dual walk. Every
listed face is attained, and V - E + F = 2 (integer-division-free).
The conditions are checked on input rings; they say nothing about the
compiler, the chosen spanning tree or the residual chord pairing. -/
structure Cellular {A B : Type} (m : A → A) (face : A → B) (faces : List B)
    (boundary : List A) (todo : List (Disk A)) : Prop where
  distinct : (allEnds boundary todo).Nodup
  closed : ∀ x ∈ allEnds boundary todo, m x ∈ allEnds boundary todo
  inverse : ∀ x ∈ allEnds boundary todo, m (m x) = x
  proper : ∀ x ∈ allEnds boundary todo, m x ≠ x
  rootSize : 2 ≤ boundary.length
  rootCycle : DualCycle m face boundary
  boxCycles : ∀ b ∈ todo, DualCycle m face b.pins
  seen : ∀ v ∈ faces, ∃ x ∈ allEnds boundary todo, face x = v
  euler : 2*faces.length + 2*(1+todo.length) = (allEnds boundary todo).length + 4

private theorem first_dual_face {A B m face s xs t} (h : @DualWalk A B m face s xs t)
    (pos : 0 < xs.length) : ∃ x ∈ xs, face x = s := by
  cases xs with
  | nil => simp at pos
  | cons x _ => exact ⟨x,by simp,h.head_eq.symm⟩

theorem cellular_splice {A B} [DecidableEq A] {m : A → A} {face : A → B} {faces}
    {p u s dp} {b : Disk A} {ds left right}
    (old : Cellular m face faces (p++u::s) (dp++b::ds))
    (atDisk : b.pins = left++m u::right) :
    Cellular m face faces (p++(right++left)++s) (dp++ds) := by
  let whole := allEnds (p++u::s) (dp++b::ds)
  let after := allEnds (p++(right++left)++s) (dp++ds)
  have rearrange : whole.Perm (u::m u::after) := by
    apply List.perm_iff_count.mpr; intro x
    simp [whole,after,allEnds,List.flatMap_append,atDisk,List.count_cons]; omega
  have nd := rearrange.nodup old.distinct
  simp only [List.nodup_cons] at nd
  have uMem : u ∈ whole := rearrange.mem_iff.mpr (by simp)
  have inv := old.inverse u uMem
  have intoOld (x) (hx : x ∈ after) : x ∈ whole := rearrange.mem_iff.mpr (by simp [hx])
  have avoid (x) (hx : x ∈ after) : x ≠ u ∧ x ≠ m u := by
    constructor <;> intro he <;> subst x
    · exact nd.1 (by simp [hx])
    · exact nd.2.1 hx
  have enough := old.rootSize
  have before := congrArg List.length atDisk
  have arityBound : 2 ≤ b.pins.length := b.size ▸ (by cases b.kind <;> decide)
  simp at before enough
  have cycle := old.boxCycles b (by simp)
  rw [atDisk] at cycle
  have traceOne := remove_dart cycle
  rw [inv] at traceOne
  have traceTwo := remove_dart old.rootCycle
  obtain ⟨x,hx,fx⟩ := first_dual_face traceOne (by simp; omega)
  obtain ⟨y,hy,fy⟩ := first_dual_face traceTwo (by simp; omega)
  have hx' : x ∈ after := by simp [after,allEnds,List.append_assoc] at hx ⊢; rcases hx with h|h <;> simp [h]
  have hy' : y ∈ after := by simp [after,allEnds,List.append_assoc] at hy ⊢; rcases hy with h|h <;> simp [h]
  refine ⟨nd.2.2,?_,(fun x h => old.inverse _ (intoOld x h)),
      (fun x h => old.proper _ (intoOld x h)),?_,dual_splice inv old.rootCycle cycle,?_,?_,?_⟩
  · intro z hz
    have h := rearrange.mem_iff.mp (old.closed z (intoOld z hz))
    have reverseZ := old.inverse z (intoOld z hz)
    rcases List.mem_cons.mp h with killed|more
    · exact False.elim ((avoid z hz).2 (reverseZ.symm.trans (congrArg m killed)))
    · rcases List.mem_cons.mp more with killed|keep
      · exact False.elim ((avoid z hz).1 (reverseZ.symm.trans ((congrArg m killed).trans inv)))
      · exact keep
  · simp; omega
  · intro d hd
    apply old.boxCycles
    simp only [List.mem_append,List.mem_cons] at *
    exact hd.elim Or.inl (fun v => Or.inr (Or.inr v))
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := old.seen v hv
    have orig := rearrange.mem_iff.mp hz
    rcases List.mem_cons.mp orig with eqv|more
    · subst z; exact ⟨x,hx',fx⟩
    · rcases List.mem_cons.mp more with eqv|keep
      · subst z; exact ⟨y,hy',fy⟩
      · exact ⟨z,keep,rfl⟩
  · have len := rearrange.length_eq
    have last := old.euler
    change 2*faces.length+2*(1+(dp++ds).length) = after.length+4
    change 2*faces.length+2*(1+(dp++b::ds).length) = whole.length+4 at last
    simp at len last ⊢; omega

/-- Every attachment along the computed spanning tree preserves all the
face data and the Euler certificate. Applying the dual crossing lemma
leaves an ordinary noncrossing matching, for every successful tree. -/
theorem splices_planar {A B} [DecidableEq A] [DecidableEq B]
    {m : A → A} {face : A → B} {faces xs todo cmds final}
    (unique : faces.Nodup) (input : Cellular m face faces xs todo)
    (splices : Splices m xs todo cmds final) : Matching m final := by
  induction splices with
  | finish =>
    have simpEnds : ∀ xs : List A, allEnds xs [] = xs := by simp [allEnds]
    have euler := input.euler
    simp only [simpEnds,List.length_nil,Nat.add_zero] at euler
    refine ⟨by simpa [allEnds] using input.distinct,?_,?_,?_,?_⟩
    · simpa [allEnds] using input.closed
    · simpa [allEnds] using input.inverse
    · simpa [allEnds] using input.proper
    · apply euler_noncrossing _ _ _ faces input.rootCycle (by simpa [allEnds] using input.distinct) unique
      · simpa [allEnds] using input.closed
      · simpa [allEnds] using input.inverse
      · simpa [allEnds] using input.seen
      · omega
  | attach atDisk _ ih => exact ih (cellular_splice input atDisk)

/-- The actual compiler succeeds on any connected genus-zero rotation
system with the standard finite face data. If disconnected, it produces
the constant two-circle program. -/
theorem compile_plane_total {A B} [DecidableEq A] [DecidableEq B]
    (m : A → A) {faces : List B} (face : A → B) (b : Disk A) (bs : List (Disk A))
    (unique : faces.Nodup) (plane : Cellular m face faces b.pins bs) :
    ∃ prg, compileDisks m (b::bs) = some prg ∧
      Strip.WellFormed 0 (prg.flatMap Macro.events) ∧
      (prg.flatMap Macro.events).length ≤ 32*(bs.length+1) := by
  have result := growth_correct m b.pins bs bs.length (Nat.le_refl _)
  cases hg : grow m bs.length b.pins bs with
  | fuelExhausted => simp [hg] at result
  | disconnected =>
    refine ⟨_,by simp [compileDisks,hg],constant_valid false,?_⟩
    change 4 ≤ 32*(bs.length+1); omega
  | success cmds final =>
    rw [hg] at result
    obtain ⟨caps,comp,splices,valid⟩ :=
      successful_plan (m := m) b bs hg (splices_planar unique plane result)
    exact ⟨_,comp,assembled_valid splices valid⟩

end DiceReduction.Plane