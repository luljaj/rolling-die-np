import DiceReduction.GraphPatchPorts
import DiceReduction.GraphPageBlocks

namespace DiceReduction.Graph.Rotation

/-- Move the starting point of the disk's boundary numbering. -/
theorem Fills.rotate {D J K} (P : Patch D J K) {xs ys : List D} (h : Fills P (xs++ys)) :
    Fills P (ys++xs) := by
  apply Fills.mk (uniqueDarts:=h.uniqueDarts) (allInternal:=h.allInternal)
    (inverse:=h.inverse) (proper:=h.proper) (paired:=h.paired)
    (cycles:=h.cycles) (uniqueFaces:=h.uniqueFaces) (listed:=h.listed)
    (attained:=h.attained) (euler:=h.euler)
  · exact h.layout.trans (((List.perm_append_comm.map Sum.inl).append_right _))
  · intro d hd; exact h.portFront d (List.perm_append_comm.mem_iff.mp hd)
  · exact h.portBack.rotate

private def flipSector : Fin (n+1) ⊕ K → Fin (n+1) ⊕ K
  | .inl i => .inl (spinePrev i)
  | .inr k => .inr k

/-- Reflect the whole disk. Local rows and the boundary change handedness,
and each exterior sector receives the name of its new leading port. -/
def Patch.mirror (P : Patch (Fin (n+1)) J K) : Patch (Fin (n+1)) J K where
  rows := P.rows.map List.reverse
  internal := P.internal
  mate := P.mate
  front := fun d => flipSector (P.back d)
  back := fun d => flipSector (P.front d)
  faces := P.faces

private theorem flipped_walk {A B C} (f g : A→B) (lab : B→C) {xs} (h : SideCycle f g xs) :
    SideCycle (lab ∘ g) (lab ∘ f) xs.reverse := by
  obtain ⟨t,w⟩ := h
  obtain ⟨v,z⟩ := map_cycle lab id (show SideCycle g f xs.reverse from ⟨t,reverse_walk w⟩)
    (f':=lab∘g) (g':=lab∘f) (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨v,by simpa using z⟩

private theorem reverse_rows (xss : List (List A)) : (xss.map List.reverse).flatten.Perm xss.flatten := by
  induction xss with | nil => exact .nil | cons x xs ih => exact (List.reverse_perm _).append ih

theorem Fills.mirror {n J K} (P : Patch (Fin (n+1)) J K) (h : Fills P (List.finRange (n+1)))
    (next : ∀ i, P.back (.inl i)=.inl (spineNext i)) :
    Fills P.mirror (List.finRange (n+1)).reverse := by
  have port (i) := h.portFront i (List.mem_ofFn.mpr ⟨i,rfl⟩)
  refine ⟨(reverse_rows _).trans (h.layout.trans (((List.reverse_perm _).symm.map Sum.inl).append_right _)),
    h.uniqueDarts,h.allInternal,h.inverse,h.proper,?_,?_,?_,?_,h.uniqueFaces,?_,?_,?_⟩
  · intro i _; simp [Patch.mirror,next,flipSector]
  · have cyc := flipped_walk (fun i : Fin (n+1) => (Sum.inl i : Fin (n+1) ⊕ K))
      (fun i=>P.back (.inl i)) flipSector h.portBack
    have e := map_cycle id id cyc (f':=Sum.inl) (g':=fun i=>P.mirror.back (.inl i))
        (fun i _=>by simp [Function.comp_def,next,flipSector])
        (fun i _=>by simp [Function.comp_def,Patch.mirror,port])
    simpa using e
  · intro j; simp [Patch.mirror,h.paired,h.inverse]
  · intro row hr
    obtain ⟨xs,mem,rfl⟩ := List.mem_map.mp hr
    exact flipped_walk _ _ flipSector (h.cycles xs mem)
  · intro j k eq
    rw [show P.mirror.front (.inr j)=flipSector (P.front (.inr (P.mate j))) by simp [Patch.mirror,h.paired]] at eq
    cases val : P.front (.inr (P.mate j)) with
    | inl i => simp [val,flipSector] at eq
    | inr k' => have e : k'=k := by simpa [val,flipSector] using eq
                exact e ▸ h.listed _ _ val
  · intro k mem
    obtain ⟨j,front⟩ := h.attained k mem
    exact ⟨P.mate j,by simp [Patch.mirror,h.paired,h.inverse,front,flipSector]⟩
  · simpa [Patch.mirror] using h.euler

end DiceReduction.Graph.Rotation

