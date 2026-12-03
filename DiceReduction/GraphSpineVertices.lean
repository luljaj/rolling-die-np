import DiceReduction.GraphSpine
import DiceReduction.GraphPatchFamily

namespace DiceReduction.Graph.Rotation.Spine
open DiceReduction.Graph

/-- Vertex names for simultaneously substituting station and hub disks.
Using the positions of actual stars permits different page hub types. -/
abbrev Vertex (U : PageBlocks G A n) (L : PageBlocks H B n) :=
  Fin (n+1) ⊕ (Fin U.page.stars.length ⊕ Fin L.page.stars.length)

def vertices (U : PageBlocks G A n) (L : PageBlocks H B n) : List (Vertex U L) :=
  bothSides (List.finRange (n+1))
    (bothSides (List.finRange U.page.stars.length) (List.finRange L.page.stars.length))

def ports (U : PageBlocks G A n) (L : PageBlocks H B n) : Vertex U L→List (SpineDart n A B)
  | .inl i => station U L i
  | .inr (.inl i) => topRow U.page.stars[i.val]
  | .inr (.inr i) => bottomRow L.page.stars[i.val]

theorem vertices_unique (U : PageBlocks G A n) (L : PageBlocks H B n) :
    (vertices U L).Nodup := sum_nodup (fin_unique _) (sum_nodup (fin_unique _) (fin_unique _))

theorem vertex_present (U : PageBlocks G A n) (L : PageBlocks H B n) (v : Vertex U L) :
    v∈vertices U L := by
  cases v with
  | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,fin_present _,rfl⟩)
  | inr v =>
    apply List.mem_append_right
    apply List.mem_map.mpr; refine ⟨v,?_,rfl⟩
    cases v with
    | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,fin_present _,rfl⟩)
    | inr i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i,fin_present _,rfl⟩)

theorem port_rows [DecidableEq A] [DecidableEq B] (U : PageBlocks G A n) (L : PageBlocks H B n) :
    (map U L).rings = (vertices U L).map (ports U L) := by
  have mapped {T C : Type} (xs : List T) (f : T→C) :
      (List.finRange xs.length).map (fun i => f xs[i.val])=xs.map f := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂; simp
  simp [map,vertices,bothSides,ports,List.map_map,Function.comp_def,mapped,List.append_assoc]

theorem substitute_disks [DecidableEq A] [DecidableEq B] (U : PageBlocks G A n) (L : PageBlocks H B n)
    {J K : Vertex U L→Type} (patch : ∀v, Patch (SpineDart n A B) (J v) (K v))
    (ok : ∀ v, Fills (patch v) (ports U L v)) : Sphere (substitute (map U L) (vertices U L) patch) :=
  substitute_sphere _ _ _ _ (sphere U L) (vertices_unique U L) (vertex_present U L) (port_rows U L) ok

end DiceReduction.Graph.Rotation.Spine