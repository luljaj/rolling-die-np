import DiceReduction.GraphPatchFamily

namespace DiceReduction.Graph.Rotation
open DiceReduction.Graph

def renamePort {A D J} (name : A→D) : A⊕J → D⊕J
  | .inl a => .inl (name a)
  | .inr j => .inr j

def renameSide {A D J K} (side : A⊕J→A⊕K) (name : A→D) (localName : D→Option A) : D⊕J→D⊕K
  | .inl d => match localName d with
    | none => .inl d
    | some a => renamePort name (side (.inl a))
  | .inr j => renamePort name (side (.inr j))

/-- Use a patch with small numbered ports under their actual coarse dart
names. Darts outside the chosen port list cannot occur in a patch row. -/
def Patch.rename {A D J K} (P : Patch A J K) (name : A→D) (localName : D→Option A) :
    Patch D J K where
  rows := P.rows.map (List.map (renamePort name))
  internal := P.internal
  mate := P.mate
  front := renameSide P.front name localName
  back := renameSide P.back name localName
  faces := P.faces

theorem rename_fills {A D J K} (P : Patch A J K) {ports} (h : Fills P ports)
    (name : A→D) (localName : D→Option A) (inverse : ∀ a∈ports, localName (name a) = some a) :
    Fills (P.rename name localName) (ports.map name) := by
  have compat {s : A⊕J→A⊕K} {x} (mem : x∈P.rows.flatten) :
      renameSide s name localName (renamePort name x) = renamePort name (s x) := by
    cases x with
    | inl a =>
      have hit := h.layout.mem_iff.mp mem
      have valid : a∈ports := by simpa using hit
      simp [renamePort,renameSide,inverse a valid]
    | inr j => rfl
  refine ⟨?_,h.uniqueDarts,h.allInternal,h.inverse,h.proper,?_,?_,?_,?_,h.uniqueFaces,?_,?_,?_⟩
  · simpa only [Patch.rename,mapped_flatten,List.map_append,List.map_map,Function.comp_def,renamePort]
      using h.layout.map (renamePort name)
  · intro d hit
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hit
    simp [Patch.rename,renameSide,inverse a ha,h.portFront a ha,renamePort]
  · apply map_cycle (renamePort name) name h.portBack (fun _ _ => rfl)
    intro a ha
    simp [Patch.rename,renameSide,inverse a ha]
  · intro j
    simp [Patch.rename,renameSide,h.paired]
  · intro xs hv
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hv
    exact map_cycle (renamePort name) (renamePort name) (h.cycles row hr)
      (fun x hx => compat (List.mem_flatten.mpr ⟨_,hr,hx⟩))
      (fun x hx => compat (List.mem_flatten.mpr ⟨_,hr,hx⟩))
  · intro j k eqv
    cases val : P.front (.inr j) with
    | inl q => simp [Patch.rename,renameSide,renamePort,val] at eqv
    | inr w =>
      have same : w=k := by simpa [Patch.rename,renameSide,renamePort,val] using eqv
      exact same ▸ h.listed j w val
  · intro k mem
    obtain ⟨j,val⟩ := h.attained k mem
    exact ⟨j,by simp [Patch.rename,renameSide,renamePort,val]⟩
  · simpa [Patch.rename] using h.euler

def findPort {A D} [DecidableEq D] (ports : List A) (name : A→D) (d : D) :=
  ports.find? (fun a => decide (name a = d))

theorem find_port {A D} [DecidableEq D] (ports : List A) (name : A→D)
    (inj : ∀ a∈ports, ∀ b∈ports, name a = name b → a=b) {a} (ha : a∈ports) :
    findPort ports name (name a)=some a := by
  cases res : findPort ports name (name a) with
  | none =>
    have miss := List.find?_eq_none.mp res a ha
    simp at miss
  | some b =>
    have valid := List.find?_some res
    have present := List.mem_of_find?_eq_some res
    exact congrArg some (inj b present a ha (by simpa using valid))

/-- Embed actual Fin k ports by a one-to-one naming table. -/
theorem number_ports {D J K k} [DecidableEq D] (P : Patch (Fin k) J K)
    (h : Fills P (List.finRange k)) (name : Fin k→D) (inj : ∀ a b, name a=name b → a=b) :
    Fills (P.rename name (findPort (List.finRange k) name)) ((List.finRange k).map name) :=
  rename_fills P h name _ (fun _ ha => find_port _ _ (fun a _ b _ => inj a b) ha)

end DiceReduction.Graph.Rotation