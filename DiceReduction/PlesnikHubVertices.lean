import DiceReduction.PlesnikHubVerticesCore
import DiceReduction.PlesnikHubBijection
import DiceReduction.PlesnikBodyRows

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation SlotGraph PortGraphs

attribute [local irreducible] routedProgram

/-!
# Surface-to-RoutedGraph Hub Vertex Naming and Local Hub Arrows

This module combines:
- `PlesnikHubVerticesCore` (template `singleList`/`crossList` internal-row bijection,
  physical disk edge agreement, `stepPortMap` preservation, and `ProgramVertex` bijection),
- `PlesnikHubBijection` (`hubToOp`/`opToHub`, `singleHubPlacement`/`crossHubPlacement`), and
- `PlesnikBodyRows` (`railRow`, `baseNames`, `base_row_census`)

to establish:
1. A unified `hubPlacement` identifying every installed hub disk `hubPiece s h` with the
   certified `opDisk (hubOp F h)` (mirrored on upper hubs) bound to `hubBindOrder h (hubRing F s.spokes h)`.
2. Pure, constructive bijections `SurfaceVertex F ↔ (routedGraph F).Vertex ↔ Fin (numbering F).size`
   combining `RailVertex F` (old base vertices) with physical hub row indices `(h, r)` (8 or 56 per hub),
   parameterized only by `RoutedSeparated F`.
3. Exact global row census of `(surface s).rings` indexed by `SurfaceVertex F` and
   `Fin (numbering F).size` (`surface_rings_eq`, `surface_rings_perm_fin`).
4. Exact bidirectional agreement between internal hub arrows in `(routedGraph F).graph` /
   `(numberedGraph F)` and mated internal darts in `(surface s).rings` / `(surface s).mate`,
   together with exact boundary port dart identification (`hubPortDart`, `surfaceToRouted_hub_srcPort`,
   `surfaceToRouted_hub_dstPort`, `routed_hub_outgoing_cases`).
-/

/-! ### Generic pure bijection and placement-dart helpers -/

/-- Pure constructive bijection between two types with verified two-sided inverses. -/
structure Bijection (A B : Type) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

def Bijection.trans {A B C : Type} (f : Bijection A B) (g : Bijection B C) : Bijection A C where
  toFun a := g.toFun (f.toFun a)
  invFun c := f.invFun (g.invFun c)
  left_inv a := by simp [g.left_inv, f.left_inv]
  right_inv c := by simp [f.right_inv, g.right_inv]

theorem Bijection.toFun_injective {A B : Type} (f : Bijection A B) {a₁ a₂ : A}
    (eqv : f.toFun a₁ = f.toFun a₂) : a₁ = a₂ := by
  simpa only [f.left_inv] using congrArg f.invFun eqv

theorem Bijection.invFun_injective {A B : Type} (f : Bijection A B) {b₁ b₂ : B}
    (eqv : f.invFun b₁ = f.invFun b₂) : b₁ = b₂ := by
  simpa only [f.right_inv] using congrArg f.toFun eqv

private def programBijection [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc)) :
    Bijection (ProgramVertex W ops) (patchProgram g loc ops).Vertex where
  toFun := programVertexToGraph g loc ops sep
  invFun := graphToProgramVertex g loc ops
  left_inv := graphToProgramVertex_programVertexToGraph g loc ops sep
  right_inv := programVertexToGraph_graphToProgramVertex g loc ops sep

private def numberingBijection (num : Numbering V) : Bijection V (Fin num.size) where
  toFun := num.encode
  invFun := num.decode
  left_inv := num.left
  right_inv := num.right

private def placedInternalDart {D J K : Type} {I : Type} {xs : I → List D}
    {P : ∀ i, NamedDisk D (xs i)} {k : Nat} {bound : List D}
    {t : Graph.Rotation.Patch (Fin k) J K}
    (i : I) (pl : HubPlacement bound t (P i)) (x : J) :
    D ⊕ Sigma (fun h => (P h).J) :=
  Sum.inr ⟨i, pl.seg x⟩

private theorem placedInternalDart_inj {D J K : Type} {I : Type} {xs : I → List D}
    {P : ∀ i, NamedDisk D (xs i)} {k : Nat} {bound : List D}
    {t : Graph.Rotation.Patch (Fin k) J K}
    (i : I) (pl : HubPlacement bound t (P i)) {x y : J}
    (eqv : placedInternalDart (P := P) i pl x = placedInternalDart (P := P) i pl y) :
    x = y := by
  have hseg : pl.seg x = pl.seg y := eq_of_heq (Sigma.mk.inj (Sum.inr.inj eqv)).2
  have h := congrArg pl.unseg hseg
  rw [pl.left, pl.left] at h
  exact h

private theorem placedInternalDart_mate {D F J K : Type} {I : Type} {xs : I → List D}
    {R : Graph.Rotation.Map D F} {vs : List I} {rest : List (List D)}
    {P : ∀ i, NamedDisk D (xs i)} {k : Nat} {bound : List D}
    {t : Graph.Rotation.Patch (Fin k) J K}
    (i : I) (pl : HubPlacement bound t (P i)) (x : J) :
    (substituteFront R vs (fun h => (P h).patch) rest).mate (placedInternalDart (P := P) i pl x) =
      placedInternalDart (P := P) i pl (t.mate x) := by
  change (Sum.inr (Sigma.mk (β := fun h => (P h).J) i ((P i).patch.mate (pl.seg x))) : D ⊕ _) = Sum.inr ⟨i, pl.seg (t.mate x)⟩
  rw [pl.mates x]

private def placedDartMap {D J K : Type} {I : Type} {xs : I → List D}
    {P : ∀ i, NamedDisk D (xs i)} {k : Nat} {bound : List D}
    {t : Graph.Rotation.Patch (Fin k) J K}
    (i : I) (pl : HubPlacement bound t (P i)) :
    Fin k ⊕ J → D ⊕ Sigma (fun h => (P h).J)
  | .inl p => Sum.inl (bound.get (p.cast pl.width.symm))
  | .inr x => placedInternalDart (P := P) i pl x

private theorem placedRow_eq_map {D J K : Type} {I : Type} {xs : I → List D}
    {P : ∀ i, NamedDisk D (xs i)} {k : Nat} {bound : List D}
    {t : Graph.Rotation.Patch (Fin k) J K}
    (i : I) (pl : HubPlacement bound t (P i)) (r : Nat) (hr : r < t.rows.length) :
    ((P i).patch.rows[r]'(by rw [pl.rows, List.length_map]; exact hr)).map (attach i) =
      (t.rows[r]'hr).map (placedDartMap (P := P) i pl) := by
  have hget :
      (P i).patch.rows[r]'(by rw [pl.rows, List.length_map]; exact hr) =
      (t.rows[r]'hr).map (Sum.elim
        (fun p : Fin k => Sum.inl (bound.get (p.cast pl.width.symm)))
        (fun j => Sum.inr (pl.seg j))) := by
    have eq := congrArg (fun rs => rs[r]?) pl.rows
    dsimp only at eq
    have hr' : r < (P i).patch.rows.length := by rw [pl.rows, List.length_map]; exact hr
    rw [List.getElem?_eq_getElem hr', List.getElem?_map, List.getElem?_eq_getElem hr] at eq
    exact Option.some.inj eq
  rw [hget, List.map_map]
  congr 1
  funext x
  cases x <;> rfl

private theorem eq_of_nodup_get {xs : List α} (nd : xs.Nodup) {i j : Fin xs.length}
    (eqv : xs.get i = xs.get j) : i = j := by
  apply Fin.ext
  by_cases same : i.val = j.val
  · exact same
  · have ord : i.val < j.val ∨ j.val < i.val := by omega
    rcases ord with lt | gt
    · exact False.elim (List.pairwise_iff_getElem.mp nd i.val j.val i.isLt j.isLt lt eqv)
    · exact False.elim (List.pairwise_iff_getElem.mp nd j.val i.val j.isLt i.isLt gt eqv.symm)

private theorem placedDartMap_injective {D J K : Type} {I : Type} {xs : I → List D}
    {P : ∀ i, NamedDisk D (xs i)} {k : Nat} {bound : List D} (nd : bound.Nodup)
    {t : Graph.Rotation.Patch (Fin k) J K}
    (i : I) (pl : HubPlacement bound t (P i)) {x y : Fin k ⊕ J}
    (eqv : placedDartMap (P := P) i pl x = placedDartMap (P := P) i pl y) : x = y := by
  cases x with
  | inl p₁ =>
    cases y with
    | inl p₂ =>
      have hd : bound.get (p₁.cast pl.width.symm) = bound.get (p₂.cast pl.width.symm) :=
        Sum.inl.inj eqv
      have hfin := eq_of_nodup_get nd hd
      have hv := congrArg (fun z : Fin bound.length => z.val) hfin
      exact congrArg Sum.inl (Fin.ext hv)
    | inr _ => cases eqv
  | inr j₁ =>
    cases y with
    | inl _ => cases eqv
    | inr j₂ => exact congrArg Sum.inr (placedInternalDart_inj (P := P) i pl eqv)

/-! ### Unified hub disk placement on `surface s` -/

/-- The patch operation in `routedProgram F` matched to geometric hub `h`. -/
abbrev hubOp (F : Formula n) (h : HubIndex F) : SlotGraph.Patch (Name F) :=
  (routedProgram F).get (hubToOp F h)

/-- Number of physical rows (8 for single, 56 for crossing) in hub `h`. -/
abbrev hubRowCount (F : Formula n) (h : HubIndex F) : Nat :=
  rowCount (hubOp F h)

/-- Number of internal disk edges (10 for single, 80 for crossing) in hub `h`. -/
abbrev hubEdgeCount (F : Formula n) (h : HubIndex F) : Nat :=
  edgeCount (hubOp F h)

/-- Number of interior disk faces (3 for single, 25 for crossing) in hub `h`. -/
abbrev hubFaceCount (F : Formula n) (h : HubIndex F) : Nat :=
  faceCount (hubOp F h)

/-- The disk patch (mirrored when `top = true`) for an operation `op`. -/
def placedPatch (top : Bool) (op : SlotGraph.Patch V) :
    Graph.Rotation.Patch (Fin (2 * slotCount op + 2)) (Fin (edgeCount op) × Bool) (Fin (faceCount op)) :=
  if top then (opDisk op).patch.mirror else (opDisk op).patch

theorem placedPatch_rows_length (top : Bool) (op : SlotGraph.Patch V) :
    (placedPatch top op).rows.length = rowCount op := by
  cases top <;> simp [placedPatch, Graph.Rotation.Patch.mirror, opDisk_rows_length]

theorem placedPatch_mate (top : Bool) (op : SlotGraph.Patch V)
    (j : Fin (edgeCount op)) (b : Bool) :
    (placedPatch top op).mate (j, b) = (j, !b) := by
  cases top <;> rfl

theorem placedPatch_mem_row_iff (top : Bool) (op : SlotGraph.Patch V) (r : Fin (rowCount op))
    (x : Fin (2 * slotCount op + 2) ⊕ (Fin (edgeCount op) × Bool)) :
    x ∈ (placedPatch top op).rows[r.val]'(by rw [placedPatch_rows_length]; exact r.isLt) ↔
      x ∈ (opDisk op).patch.rows[r.val]'(by rw [opDisk_rows_length]; exact r.isLt) := by
  cases top with
  | false => exact Iff.rfl
  | true => exact opDisk_mirror_mem_iff op r x

private def hubPlacementAux {F : Formula n} (s : SpokeData F) (h : HubIndex F) :
    (op : SlotGraph.Patch (Name F)) → routedOp F (hubToOp F h) = op →
    HubPlacement (hubBindOrder h (hubRing F s.spokes h))
      (placedPatch (hubIsTop F h) op) (hubPiece s h)
  | .single _, hop => singleHubPlacement s h (by rw [hop]; rfl)
  | .crossing _ _, hop => crossHubPlacement s h (by rw [hop]; rfl)

/-- Unified placement of `hubPiece s h` against `placedPatch (hubIsTop F h) (hubOp F h)`
bound to `hubBindOrder h (hubRing F s.spokes h)`. -/
def hubPlacement {F : Formula n} (s : SpokeData F) (h : HubIndex F) :
    HubPlacement (hubBindOrder h (hubRing F s.spokes h))
      (placedPatch (hubIsTop F h) (hubOp F h)) (hubPiece s h) :=
  hubPlacementAux s h (hubOp F h) rfl

theorem hubPiece_rows_length {F : Formula n} (s : SpokeData F) (h : HubIndex F) :
    (hubPiece s h).patch.rows.length = hubRowCount F h := by
  rw [(hubPlacement s h).rows, List.length_map, placedPatch_rows_length]

/-! ### Physical darts and rows of `surface s` at installed hubs -/

/-- Dart type of the assembled rotation system `surface s`. -/
abbrev SurfaceDart {F : Formula n} (s : SpokeData F) :=
  RealDart F ⊕ Sigma (fun h : HubIndex F => (hubPiece s h).J)

/-- Physical row of `surface s` at hub `h` and disk row index `r`. -/
def hubSurfaceRow {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (r : Fin (hubRowCount F h)) : List (SurfaceDart s) :=
  ((hubPiece s h).patch.rows[r.val]'(by rw [hubPiece_rows_length]; exact r.isLt)).map (attach h)

/-- Physical internal dart of `surface s` for hub `h`, disk edge `j`, and direction `b`
(`false` = outgoing, `true` = incoming). -/
def hubInternalDart {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (j : Fin (hubEdgeCount F h)) (b : Bool) : SurfaceDart s :=
  placedInternalDart (P := hubPiece s) h (hubPlacement s h) (j, b)

/-- Physical boundary port dart of `surface s` for hub `h` and template port `p`. -/
def hubPortDart {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (p : TemplateBase (hubOp F h)) : SurfaceDart s :=
  Sum.inl ((hubBindOrder h (hubRing F s.spokes h)).get (p.cast (hubPlacement s h).width.symm))

theorem surface_mate_hubInternalDart {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (j : Fin (hubEdgeCount F h)) (b : Bool) :
    (surface s).mate (hubInternalDart s h j b) = hubInternalDart s h j (!b) := by
  unfold surface hubInternalDart
  rw [placedInternalDart_mate (P := hubPiece s) h (hubPlacement s h) (j, b), placedPatch_mate]

private theorem hubBindOrder_perm {F : Formula n} (h : HubIndex F) (xs : List α) :
    (hubBindOrder h xs).Perm xs := by
  unfold hubBindOrder
  dsimp only
  split <;> split
  · exact List.reverse_perm _
  · exact List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop 2 xs))
  · exact List.reverse_perm _
  · exact List.Perm.refl _

private theorem hubBindOrder_nodup {F : Formula n} (s : SpokeData F) (h : HubIndex F) :
    (hubBindOrder h (hubRing F s.spokes h)).Nodup :=
  (hubBindOrder_perm h (hubRing F s.spokes h)).symm.nodup (hub_no_duplicate s h)

private theorem hubSurfaceRow_eq_map {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (r : Fin (hubRowCount F h)) :
    hubSurfaceRow s h r =
      ((placedPatch (hubIsTop F h) (hubOp F h)).rows[r.val]'(by
          rw [placedPatch_rows_length]; exact r.isLt)).map
        (placedDartMap (P := hubPiece s) h (hubPlacement s h)) := by
  unfold hubSurfaceRow
  exact placedRow_eq_map (P := hubPiece s) h (hubPlacement s h) r.val
    (by rw [placedPatch_rows_length]; exact r.isLt)

theorem hubInternalDart_mem_row_iff {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (j : Fin (hubEdgeCount F h)) (b : Bool) (r : Fin (hubRowCount F h)) :
    hubInternalDart s h j b ∈ hubSurfaceRow s h r ↔
      Sum.inr (j, b) ∈ (opDisk (hubOp F h)).patch.rows[r.val]'(by rw [opDisk_rows_length]; exact r.isLt) := by
  rw [hubSurfaceRow_eq_map]
  constructor
  · intro mem
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp mem
    have hxeq : x = Sum.inr (j, b) :=
      placedDartMap_injective (P := hubPiece s) (hubBindOrder_nodup s h) h (hubPlacement s h) heq
    subst hxeq
    exact (placedPatch_mem_row_iff (hubIsTop F h) (hubOp F h) r (Sum.inr (j, b))).mp hx
  · intro mem
    exact List.mem_map.mpr ⟨Sum.inr (j, b),
      (placedPatch_mem_row_iff (hubIsTop F h) (hubOp F h) r (Sum.inr (j, b))).mpr mem, rfl⟩

theorem hubInternalDart_out_mem_iff {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (j : Fin (hubEdgeCount F h)) (r : Fin (hubRowCount F h)) :
    hubInternalDart s h j false ∈ hubSurfaceRow s h r ↔ r = opDisk_srcRow (hubOp F h) j :=
  (hubInternalDart_mem_row_iff s h j false r).trans (opDisk_out_mem_row_iff (hubOp F h) j r)

theorem hubInternalDart_in_mem_iff {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (j : Fin (hubEdgeCount F h)) (r : Fin (hubRowCount F h)) :
    hubInternalDart s h j true ∈ hubSurfaceRow s h r ↔ r = opDisk_dstRow (hubOp F h) j :=
  (hubInternalDart_mem_row_iff s h j true r).trans (opDisk_in_mem_row_iff (hubOp F h) j r)

theorem hubPortDart_mem_row_iff {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (p : TemplateBase (hubOp F h)) (r : Fin (hubRowCount F h)) :
    hubPortDart s h p ∈ hubSurfaceRow s h r ↔ r = opDisk_portRow (hubOp F h) p := by
  rw [hubSurfaceRow_eq_map]
  constructor
  · intro mem
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp mem
    have hxeq : x = Sum.inl p :=
      placedDartMap_injective (P := hubPiece s) (hubBindOrder_nodup s h) h (hubPlacement s h) heq
    subst hxeq
    have hmem := (placedPatch_mem_row_iff (hubIsTop F h) (hubOp F h) r (Sum.inl p)).mp hx
    exact (opDisk_port_mem_row_iff (hubOp F h) p r).mp hmem
  · intro hr
    have hmem := (opDisk_port_mem_row_iff (hubOp F h) p r).mpr hr
    exact List.mem_map.mpr ⟨Sum.inl p,
      (placedPatch_mem_row_iff (hubIsTop F h) (hubOp F h) r (Sum.inl p)).mpr hmem, rfl⟩

theorem hubSurfaceRow_dart_cases {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (r : Fin (hubRowCount F h)) {d : SurfaceDart s} (hd : d ∈ hubSurfaceRow s h r) :
    (∃ j : Fin (hubEdgeCount F h),
      r = opDisk_srcRow (hubOp F h) j ∧ d = hubInternalDart s h j false) ∨
    (∃ j : Fin (hubEdgeCount F h),
      r = opDisk_dstRow (hubOp F h) j ∧ d = hubInternalDart s h j true) ∨
    (∃ i : Fin (slotCount (hubOp F h) + 1),
      r = opDisk_portRow (hubOp F h) (srcStub i) ∧ d = hubPortDart s h (srcStub i)) ∨
    (∃ i : Fin (slotCount (hubOp F h) + 1),
      r = opDisk_portRow (hubOp F h) (dstStub i) ∧ d = hubPortDart s h (dstStub i)) := by
  rw [hubSurfaceRow_eq_map] at hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  have hmem := (placedPatch_mem_row_iff (hubIsTop F h) (hubOp F h) r x).mp hx
  cases x with
  | inr jb =>
    rcases jb with ⟨j, b⟩
    cases b with
    | false => exact Or.inl ⟨j, (opDisk_out_mem_row_iff (hubOp F h) j r).mp hmem, rfl⟩
    | true => exact Or.inr (Or.inl ⟨j, (opDisk_in_mem_row_iff (hubOp F h) j r).mp hmem, rfl⟩)
  | inl p =>
    let i : Fin (slotCount (hubOp F h) + 1) := ⟨p.val / 2, by have := p.isLt; omega⟩
    by_cases heven : p.val % 2 = 0
    · have hp : p = srcStub i := Fin.ext (by change p.val = 2 * (p.val / 2); omega)
      rw [hp] at hmem ⊢
      exact Or.inr (Or.inr (Or.inl ⟨i, (opDisk_port_mem_row_iff (hubOp F h) (srcStub i) r).mp hmem, rfl⟩))
    · have hp : p = dstStub i := Fin.ext (by change p.val = 2 * (p.val / 2) + 1; omega)
      rw [hp] at hmem ⊢
      exact Or.inr (Or.inr (Or.inr ⟨i, (opDisk_port_mem_row_iff (hubOp F h) (dstStub i) r).mp hmem, rfl⟩))

private theorem flatMap_pair_getElem {α β : Type} (f g : α → β) (xs : List α)
    (i : Nat) (hi : i < xs.length) :
    (xs.flatMap (fun a => [f a, g a]))[2 * i]'(by
      simp [List.length_flatMap, List.map_const']; omega) = f xs[i] ∧
    (xs.flatMap (fun a => [f a, g a]))[2 * i + 1]'(by
      simp [List.length_flatMap, List.map_const']; omega) = g xs[i] := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ k =>
      have hk : k < xs.length := Nat.lt_of_succ_lt_succ hi
      have rec := ih k hk
      simpa [List.flatMap_cons, Nat.mul_succ, Nat.add_assoc] using rec

theorem templateArms_length {F : Formula n} (h : HubIndex F) :
    (templateArms (scheduledAt F (hubToOp F h))).length = slotCount (hubOp F h) + 1 := by
  have eq := congrArg List.length (hub_templateArms_tags F h)
  simp only [List.length_map] at eq
  rw [eq]
  change (opSlots (hubOp F h)).length = slotCount (hubOp F h) + 1
  cases hubOp F h <;> rfl

theorem hubPortDart_src_eq {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (i : Fin (slotCount (hubOp F h) + 1)) :
    hubPortDart s h (srcStub i) =
      Sum.inl (slotSourceDart s.spokes
        ((templateArms (scheduledAt F (hubToOp F h)))[i.val]'(by rw [templateArms_length]; exact i.isLt))) := by
  unfold hubPortDart
  apply congrArg Sum.inl
  have hslots := hubBindOrder_hubRing_eq_slots F s.spokes h
  have hlt : 2 * i.val < (hubBindOrder h (hubRing F s.spokes h)).length := by
    rw [(hubPlacement s h).width]; exact (srcStub i).isLt
  have hlt2 : i.val < (templateArms (scheduledAt F (hubToOp F h))).length := by
    rw [templateArms_length]; exact i.isLt
  have hget := congrArg (fun xs => xs[2 * i.val]?) hslots
  dsimp only at hget
  have hlt3 : 2 * i.val < ((templateArms (scheduledAt F (hubToOp F h))).flatMap
      (fun a => [slotSourceDart s.spokes a, slotDestDart s.spokes a])).length := by
    rw [← hslots]; exact hlt
  rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt3] at hget
  exact (Option.some.inj hget).trans
    (flatMap_pair_getElem (slotSourceDart s.spokes) (slotDestDart s.spokes) _ i.val hlt2).1

theorem hubPortDart_dst_eq {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (i : Fin (slotCount (hubOp F h) + 1)) :
    hubPortDart s h (dstStub i) =
      Sum.inl (slotDestDart s.spokes
        ((templateArms (scheduledAt F (hubToOp F h)))[i.val]'(by rw [templateArms_length]; exact i.isLt))) := by
  unfold hubPortDart
  apply congrArg Sum.inl
  have hslots := hubBindOrder_hubRing_eq_slots F s.spokes h
  have hlt : 2 * i.val + 1 < (hubBindOrder h (hubRing F s.spokes h)).length := by
    rw [(hubPlacement s h).width]; exact (dstStub i).isLt
  have hlt2 : i.val < (templateArms (scheduledAt F (hubToOp F h))).length := by
    rw [templateArms_length]; exact i.isLt
  have hget := congrArg (fun xs => xs[2 * i.val + 1]?) hslots
  dsimp only at hget
  have hlt3 : 2 * i.val + 1 < ((templateArms (scheduledAt F (hubToOp F h))).flatMap
      (fun a => [slotSourceDart s.spokes a, slotDestDart s.spokes a])).length := by
    rw [← hslots]; exact hlt
  rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt3] at hget
  exact (Option.some.inj hget).trans
    (flatMap_pair_getElem (slotSourceDart s.spokes) (slotDestDart s.spokes) _ i.val hlt2).2

/-! ### Global constructive bijection `SurfaceVertex F ↔ (routedGraph F).Vertex ↔ Fin (numbering F).size` -/

/-- Separation hypothesis for every operation in `routedProgram F`. -/
abbrev RoutedSeparated (F : Formula n) : Prop :=
  ∀ op ∈ routedProgram F, Separated (op.map Base.vertex)

set_option genInjectivity false in
/-- Global named vertices of `surface s`: either a surviving base/rail vertex `RailVertex F`
or row `row` of geometric hub `h : HubIndex F`. -/
inductive SurfaceVertex (F : Formula n) where
  | rail (v : RailVertex F)
  | hub (h : HubIndex F) (row : Fin (hubRowCount F h))

instance (F : Formula n) : DecidableEq (SurfaceVertex F) := by
  intro a b
  cases a with
  | rail u =>
    cases b with
    | rail v =>
      by_cases h : u = v
      · exact isTrue (by subst h; rfl)
      · exact isFalse (fun e => h (by cases e; rfl))
    | hub _ _ => exact isFalse (fun e => by cases e)
  | hub h₁ r₁ =>
    cases b with
    | rail _ => exact isFalse (fun e => by cases e)
    | hub h₂ r₂ =>
      by_cases hh : h₁ = h₂
      · subst hh
        by_cases hr : r₁ = r₂
        · exact isTrue (by subst hr; rfl)
        · exact isFalse (fun e => hr (by cases e; rfl))
      · exact isFalse (fun e => hh (by cases e; rfl))

/-- Convert between `SurfaceVertex F` and `ProgramVertex` of `routedProgram F`. -/
def surfaceToProgram (F : Formula n) :
    SurfaceVertex F → ProgramVertex (Base.Vertex F.length (relayNames F).length n) (routedProgram F)
  | .rail v => .base v.emit
  | .hub h r => .hub (hubToOp F h) r

/-- Inverse conversion from `ProgramVertex` of `routedProgram F` to `SurfaceVertex F`. -/
def programToSurface (F : Formula n) :
    ProgramVertex (Base.Vertex F.length (relayNames F).length n) (routedProgram F) → SurfaceVertex F
  | .base u => .rail (readRail F u)
  | .hub k r =>
    .hub (opToHub F k) (r.cast (by unfold hubRowCount hubOp; rw [hubToOp_opToHub F k]))

private theorem programToSurface_surfaceToProgram_hub {F : Formula n}
    (h : HubIndex F) (r : Fin (hubRowCount F h)) :
    programToSurface F (.hub (hubToOp F h) r) = .hub h r := by
  unfold programToSurface
  have hh : opToHub F (hubToOp F h) = h := opToHub_hubToOp F h
  have hcast : ∀ (h' : HubIndex F) (heq : h' = h)
      (hp : rowCount ((routedProgram F).get (hubToOp F h)) = rowCount ((routedProgram F).get (hubToOp F h'))),
      SurfaceVertex.hub h' (r.cast hp) = SurfaceVertex.hub h r := by
    intro h' heq hp
    subst heq
    rfl
  exact hcast (opToHub F (hubToOp F h)) hh _

theorem programToSurface_surfaceToProgram (F : Formula n) (v : SurfaceVertex F) :
    programToSurface F (surfaceToProgram F v) = v := by
  cases v with
  | rail u => simp [surfaceToProgram, programToSurface, read_emit_rail]
  | hub h r => exact programToSurface_surfaceToProgram_hub h r

private theorem surfaceToProgram_programToSurface_hub {F : Formula n}
    (k : OpIndex F) (r : Fin (rowCount ((routedProgram F).get k))) :
    surfaceToProgram F (programToSurface F (.hub k r)) = .hub k r := by
  unfold surfaceToProgram programToSurface
  have hk : hubToOp F (opToHub F k) = k := hubToOp_opToHub F k
  have hcast : ∀ (k' : OpIndex F) (heq : k' = k)
      (hp : rowCount ((routedProgram F).get k) = rowCount ((routedProgram F).get k')),
      (ProgramVertex.hub k' (r.cast hp) :
        ProgramVertex (Base.Vertex F.length (relayNames F).length n) (routedProgram F)) =
      ProgramVertex.hub k r := by
    intro k' heq hp
    subst heq
    rfl
  exact hcast (hubToOp F (opToHub F k)) hk _

theorem surfaceToProgram_programToSurface (F : Formula n)
    (v : ProgramVertex (Base.Vertex F.length (relayNames F).length n) (routedProgram F)) :
    surfaceToProgram F (programToSurface F v) = v := by
  cases v with
  | base u => simp [surfaceToProgram, programToSurface, emit_read_rail]
  | hub k r => exact surfaceToProgram_programToSurface_hub k r

/-- Constructive bijection `SurfaceVertex F ↔ ProgramVertex (Base.Vertex ...) (routedProgram F)`. -/
def surfaceProgramBijection (F : Formula n) :
    Bijection (SurfaceVertex F)
      (ProgramVertex (Base.Vertex F.length (relayNames F).length n) (routedProgram F)) where
  toFun := surfaceToProgram F
  invFun := programToSurface F
  left_inv := programToSurface_surfaceToProgram F
  right_inv := surfaceToProgram_programToSurface F

private def routedProgramBijection (F : Formula n) (sep : RoutedSeparated F) :
    Bijection (ProgramVertex (Base.Vertex F.length (relayNames F).length n) (routedProgram F))
      (routedGraph F).Vertex :=
  programBijection (Base.base F.length (relayNames F).length n) Base.vertex (routedProgram F) sep

/-- Global pure constructive bijection `SurfaceVertex F ↔ (routedGraph F).Vertex`. -/
def surfaceVertexBijection (F : Formula n) (sep : RoutedSeparated F) :
    Bijection (SurfaceVertex F) (routedGraph F).Vertex :=
  (surfaceProgramBijection F).trans (routedProgramBijection F sep)

/-- Global pure constructive bijection `SurfaceVertex F ↔ Fin (numbering F).size`. -/
def surfaceNumberingBijection (F : Formula n) (sep : RoutedSeparated F) :
    Bijection (SurfaceVertex F) (Fin (numbering F).size) :=
  (surfaceVertexBijection F sep).trans (numberingBijection (numbering F))

/-- Pure constructive map `SurfaceVertex F → (routedGraph F).Vertex`. -/
abbrev surfaceToRouted (F : Formula n) (sep : RoutedSeparated F) :
    SurfaceVertex F → (routedGraph F).Vertex :=
  (surfaceVertexBijection F sep).toFun

/-- Pure constructive inverse `(routedGraph F).Vertex → SurfaceVertex F`. -/
abbrev routedToSurface (F : Formula n) (sep : RoutedSeparated F) :
    (routedGraph F).Vertex → SurfaceVertex F :=
  (surfaceVertexBijection F sep).invFun

theorem routedToSurface_surfaceToRouted (F : Formula n) (sep : RoutedSeparated F)
    (v : SurfaceVertex F) :
    routedToSurface F sep (surfaceToRouted F sep v) = v :=
  (surfaceVertexBijection F sep).left_inv v

theorem surfaceToRouted_routedToSurface (F : Formula n) (sep : RoutedSeparated F)
    (y : (routedGraph F).Vertex) :
    surfaceToRouted F sep (routedToSurface F sep y) = y :=
  (surfaceVertexBijection F sep).right_inv y

theorem surfaceToRouted_injective (F : Formula n) (sep : RoutedSeparated F)
    {u v : SurfaceVertex F} (eqv : surfaceToRouted F sep u = surfaceToRouted F sep v) : u = v :=
  (surfaceVertexBijection F sep).toFun_injective eqv

theorem routedToSurface_injective (F : Formula n) (sep : RoutedSeparated F)
    {x y : (routedGraph F).Vertex} (eqv : routedToSurface F sep x = routedToSurface F sep y) : x = y :=
  (surfaceVertexBijection F sep).invFun_injective eqv

/-- Pure constructive map `SurfaceVertex F → Fin (numbering F).size`. -/
def surfaceToFin (F : Formula n) (sep : RoutedSeparated F) (v : SurfaceVertex F) :
    Fin (numbering F).size :=
  (surfaceNumberingBijection F sep).toFun v

/-- Pure constructive inverse `Fin (numbering F).size → SurfaceVertex F`. -/
def finToSurface (F : Formula n) (sep : RoutedSeparated F) (i : Fin (numbering F).size) :
    SurfaceVertex F :=
  (surfaceNumberingBijection F sep).invFun i

theorem finToSurface_surfaceToFin (F : Formula n) (sep : RoutedSeparated F)
    (v : SurfaceVertex F) :
    finToSurface F sep (surfaceToFin F sep v) = v :=
  (surfaceNumberingBijection F sep).left_inv v

theorem surfaceToFin_finToSurface (F : Formula n) (sep : RoutedSeparated F)
    (i : Fin (numbering F).size) :
    surfaceToFin F sep (finToSurface F sep i) = i :=
  (surfaceNumberingBijection F sep).right_inv i

theorem surfaceToFin_injective (F : Formula n) (sep : RoutedSeparated F)
    {u v : SurfaceVertex F} (eqv : surfaceToFin F sep u = surfaceToFin F sep v) : u = v :=
  (surfaceNumberingBijection F sep).toFun_injective eqv

/-! ### Global row census of `surface s` indexed by `SurfaceVertex F` and `Fin (numbering F).size` -/

/-- The physical rotation row of `surface s` belonging to any named `SurfaceVertex F`. -/
def surfaceRow {F : Formula n} (s : SpokeData F) : SurfaceVertex F → List (SurfaceDart s)
  | .rail v => (railRow v).map Sum.inl
  | .hub h r => hubSurfaceRow s h r

/-- Complete duplicate-free enumeration of all `SurfaceVertex F` in `(surface s).rings` order. -/
def surfaceNames (F : Formula n) : List (SurfaceVertex F) :=
  ((List.finRange (hubRows F).length).flatMap (fun h =>
    (List.finRange (hubRowCount F h)).map (SurfaceVertex.hub h))) ++
  (baseNames F).map SurfaceVertex.rail

theorem surfaceNames_nodup (F : Formula n) : (surfaceNames F).Nodup := by
  unfold surfaceNames
  apply List.pairwise_append.mpr
  refine ⟨?_, (base_names_unique F).map _ (fun _ _ ne eqv => ne (by cases eqv; rfl)), ?_⟩
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro h _
      exact (fin_unique (hubRowCount F h)).map _ (fun _ _ ne eqv =>
        ne (by cases eqv; rfl))
    · apply (fin_unique (hubRows F).length).imp
      intro h₁ h₂ ne a ha b hb eqv
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      exact ne (by cases eqv; rfl)
  · intro a ha b hb eqv
    obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    cases eqv

theorem surfaceNames_complete (F : Formula n) (v : SurfaceVertex F) : v ∈ surfaceNames F := by
  unfold surfaceNames
  cases v with
  | rail u =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨u, base_names_complete u, rfl⟩)
  | hub h r =>
    exact List.mem_append_left _
      (List.mem_flatMap.mpr ⟨h, fin_present h, List.mem_map.mpr ⟨r, fin_present r, rfl⟩⟩)

/-- Exact equality between `(surface s).rings` and `(surfaceNames F).map (surfaceRow s)`. -/
theorem surface_rings_eq {F : Formula n} (s : SpokeData F) :
    (surface s).rings = (surfaceNames F).map (surfaceRow s) := by
  simp only [surface, substituteFront, substitute]
  unfold surfaceNames
  rw [List.map_append, List.map_flatMap, List.map_map, base_row_census s, List.map_map]
  have rows (h : HubIndex F) :
      (hubPiece s h).patch.rows.map (List.map (attach (J := fun j => (hubPiece s j).J) h)) =
      ((List.finRange (hubRowCount F h)).map (SurfaceVertex.hub h)).map (surfaceRow s) := by
    rw [List.map_map]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, hubPiece_rows_length]
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_finRange, Function.comp_def, surfaceRow,
        hubSurfaceRow]
      rfl
  simp only [rows, Function.comp_def, surfaceRow]


private theorem count_nodup [BEq α] [LawfulBEq α] {xs : List α} (nd : xs.Nodup) (a : α) :
    xs.count a = if a ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    by_cases eq : x = a
    · subst eq; simp [List.count_cons, List.count_eq_zero.mpr fresh]
    · simp [List.count_cons, eq, Ne.symm eq, ih tail]

/-- Global row census of `surface s` indexed directly by `Fin (numbering F).size`,
ready to populate `UnorderedRows.row` and `UnorderedRows.rows`. -/
theorem surface_rings_perm_fin {F : Formula n} (s : SpokeData F) (sep : RoutedSeparated F) :
    (surface s).rings.Perm
      ((List.finRange (numbering F).size).map (fun i => surfaceRow s (finToSurface F sep i))) := by
  have hperm : ((surfaceNames F).map (surfaceToFin F sep)).Perm (List.finRange (numbering F).size) := by
    apply List.perm_iff_count.mpr
    intro i
    have hnd1 : ((surfaceNames F).map (surfaceToFin F sep)).Nodup :=
      (surfaceNames_nodup F).map _ (fun _ _ ne eqv => ne (surfaceToFin_injective F sep eqv))
    have hnd2 : (List.finRange (numbering F).size).Nodup := fin_unique _
    have hmem1 : i ∈ (surfaceNames F).map (surfaceToFin F sep) :=
      List.mem_map.mpr ⟨finToSurface F sep i, surfaceNames_complete F _, surfaceToFin_finToSurface F sep i⟩
    have hmem2 : i ∈ List.finRange (numbering F).size := fin_present i
    rw [count_nodup hnd1, count_nodup hnd2, if_pos hmem1, if_pos hmem2]
  rw [surface_rings_eq s]
  have hmap := hperm.map (fun i => surfaceRow s (finToSurface F sep i))
  simpa only [List.map_map, Function.comp_def, finToSurface_surfaceToFin F sep] using hmap

/-! ### Exact agreement between physical hub arrows on `surface s` and `(routedGraph F)` / `(numberedGraph F)` -/

theorem surfaceToRouted_hub_vertex (F : Formula n) (sep : RoutedSeparated F)
    (h : HubIndex F) (r : Fin (hubRowCount F h)) :
    surfaceToRouted F sep (.hub h r) =
      hubGraphVertex (Base.base F.length (relayNames F).length n) Base.vertex
        (routedProgram F) sep (hubToOp F h) r := by
  simp only [surfaceToRouted, surfaceVertexBijection, Bijection.trans, surfaceProgramBijection,
    surfaceToProgram, routedProgramBijection, programBijection, programVertexToGraph]

private theorem surfaceToFin_encode (F : Formula n) (sep : RoutedSeparated F) (v : SurfaceVertex F) :
    surfaceToFin F sep v = (numbering F).encode (surfaceToRouted F sep v) := by
  simp only [surfaceToFin, surfaceNumberingBijection, Bijection.trans, numberingBijection, surfaceToRouted]

private theorem renumber_adj_iff {V : Type} (num : Numbering V) (g : SlotGraph V) (x y : V) :
    (num.renumber g).adj (num.encode x) (num.encode y) ↔ g.adj x y := by
  constructor
  · rintro ⟨b, en, dst⟩
    refine ⟨b, by simpa [Numbering.renumber, num.left] using en, ?_⟩
    have h := congrArg num.decode dst
    simpa [Numbering.renumber, num.left] using h
  · rintro ⟨b, en, dst⟩
    exact ⟨b, by simpa [Numbering.renumber, num.left] using en,
      by simp [Numbering.renumber, num.left, dst]⟩

/-- Exact bidirectional agreement between internal hub edges in `(routedGraph F).graph`
and mated internal surface darts at hub `h`. -/
theorem routed_hub_internal_adj_iff {F : Formula n} (s : SpokeData F)
    (sep : RoutedSeparated F) (h : HubIndex F) (u v : Fin (hubRowCount F h)) :
    (routedGraph F).graph.adj
      (surfaceToRouted F sep (.hub h u))
      (surfaceToRouted F sep (.hub h v)) ↔
    ∃ j : Fin (hubEdgeCount F h),
      hubInternalDart s h j false ∈ surfaceRow s (.hub h u) ∧
      (surface s).mate (hubInternalDart s h j false) ∈ surfaceRow s (.hub h v) := by
  rw [surfaceToRouted_hub_vertex, surfaceToRouted_hub_vertex]
  have hcore := program_hub_internal_adj_iff
    (Base.base F.length (relayNames F).length n) Base.vertex (routedProgram F) sep (hubToOp F h) u v
  refine hcore.trans ?_
  constructor
  · rintro ⟨j, hu, hv⟩
    refine ⟨j, ?_, ?_⟩
    · exact (hubInternalDart_mem_row_iff s h j false u).mpr hu
    · rw [surface_mate_hubInternalDart]
      exact (hubInternalDart_mem_row_iff s h j true v).mpr hv
  · rintro ⟨j, hu, hv⟩
    rw [surface_mate_hubInternalDart] at hv
    exact ⟨j, (hubInternalDart_mem_row_iff s h j false u).mp hu,
      (hubInternalDart_mem_row_iff s h j true v).mp hv⟩

/-- Direct forward form: every internal disk edge `j` of hub `h` gives a mated pair of darts
in `surface s` and a matching directed arc in `(routedGraph F).graph`. -/
theorem routed_hub_internal_dart_adj {F : Formula n} (s : SpokeData F)
    (sep : RoutedSeparated F) (h : HubIndex F) (j : Fin (hubEdgeCount F h)) :
    hubInternalDart s h j false ∈ surfaceRow s (.hub h (opDisk_srcRow (hubOp F h) j)) ∧
    (surface s).mate (hubInternalDart s h j false) ∈ surfaceRow s (.hub h (opDisk_dstRow (hubOp F h) j)) ∧
    (routedGraph F).graph.adj
      (surfaceToRouted F sep (.hub h (opDisk_srcRow (hubOp F h) j)))
      (surfaceToRouted F sep (.hub h (opDisk_dstRow (hubOp F h) j))) := by
  have hout : hubInternalDart s h j false ∈ surfaceRow s (.hub h (opDisk_srcRow (hubOp F h) j)) :=
    (hubInternalDart_out_mem_iff s h j _).mpr rfl
  have hin : (surface s).mate (hubInternalDart s h j false) ∈
      surfaceRow s (.hub h (opDisk_dstRow (hubOp F h) j)) := by
    rw [surface_mate_hubInternalDart]
    exact (hubInternalDart_in_mem_iff s h j _).mpr rfl
  exact ⟨hout, hin, (routed_hub_internal_adj_iff s sep h _ _).mpr ⟨j, hout, hin⟩⟩

/-- Uniqueness of the internal disk edge `j` realizing an internal hub arrow `(u, v)`. -/
theorem routed_hub_internal_dart_unique {F : Formula n} (s : SpokeData F)
    (h : HubIndex F) (u v : Fin (hubRowCount F h)) {j₁ j₂ : Fin (hubEdgeCount F h)}
    (h₁ : hubInternalDart s h j₁ false ∈ surfaceRow s (.hub h u) ∧
          (surface s).mate (hubInternalDart s h j₁ false) ∈ surfaceRow s (.hub h v))
    (h₂ : hubInternalDart s h j₂ false ∈ surfaceRow s (.hub h u) ∧
          (surface s).mate (hubInternalDart s h j₂ false) ∈ surfaceRow s (.hub h v)) :
    j₁ = j₂ := by
  rw [surface_mate_hubInternalDart] at h₁ h₂
  exact template_internal_edge_unique (hubOp F h) u v
    ⟨(hubInternalDart_mem_row_iff s h j₁ false u).mp h₁.1,
     (hubInternalDart_mem_row_iff s h j₁ true v).mp h₁.2⟩
    ⟨(hubInternalDart_mem_row_iff s h j₂ false u).mp h₂.1,
     (hubInternalDart_mem_row_iff s h j₂ true v).mp h₂.2⟩

/-- Exact bidirectional agreement between internal hub edges in `numberedGraph F`
and mated internal surface darts at hub `h`. -/
theorem numbered_hub_internal_adj_iff {F : Formula n} (s : SpokeData F)
    (sep : RoutedSeparated F) (h : HubIndex F) (u v : Fin (hubRowCount F h)) :
    (numberedGraph F).adj
      (surfaceToFin F sep (.hub h u))
      (surfaceToFin F sep (.hub h v)) ↔
    ∃ j : Fin (hubEdgeCount F h),
      hubInternalDart s h j false ∈ surfaceRow s (.hub h u) ∧
      (surface s).mate (hubInternalDart s h j false) ∈ surfaceRow s (.hub h v) :=
  by
    rw [numberedGraph, surfaceToFin_encode, surfaceToFin_encode, renumber_adj_iff]
    exact routed_hub_internal_adj_iff s sep h u v

/-- The physical entry-port row of hub `h` maps to the `stepPortMap` image of `entryVertex`. -/
theorem surfaceToRouted_hub_srcPort (F : Formula n) (sep : RoutedSeparated F)
    (h : HubIndex F) (i : Fin (slotCount (hubOp F h) + 1)) :
    surfaceToRouted F sep (.hub h (opDisk_portRow (hubOp F h) (srcStub i))) =
      (stepPortMap (Base.base F.length (relayNames F).length n) Base.vertex
        (routedProgram F) sep (hubToOp F h)).point (entryVertex (hubOp F h) i) := by
  rw [surfaceToRouted_hub_vertex, hubGraphVertex]
  exact congrArg (stepPortMap (Base.base F.length (relayNames F).length n) Base.vertex
    (routedProgram F) sep (hubToOp F h)).point (templateVertex_srcPort (hubOp F h) i)

/-- The physical exit-port row of hub `h` maps to the `stepPortMap` image of `(exitSlot _ i).1`. -/
theorem surfaceToRouted_hub_dstPort (F : Formula n) (sep : RoutedSeparated F)
    (h : HubIndex F) (i : Fin (slotCount (hubOp F h) + 1)) :
    surfaceToRouted F sep (.hub h (opDisk_portRow (hubOp F h) (dstStub i))) =
      (stepPortMap (Base.base F.length (relayNames F).length n) Base.vertex
        (routedProgram F) sep (hubToOp F h)).point (exitSlot (hubOp F h) i).1 := by
  rw [surfaceToRouted_hub_vertex, hubGraphVertex]
  exact congrArg (stepPortMap (Base.base F.length (relayNames F).length n) Base.vertex
    (routedProgram F) sep (hubToOp F h)).point (templateVertex_dstPort (hubOp F h) i)

/-- Complete classification of every outgoing edge in `(routedGraph F).graph` leaving
a hub row vertex `(.hub h r)`: either an internal mated dart pair of `hubPiece s h`,
or an exit boundary port dart `hubPortDart s h (dstStub i)` leaving through `dstStub i`. -/
theorem routed_hub_outgoing_cases {F : Formula n} (s : SpokeData F)
    (sep : RoutedSeparated F) (h : HubIndex F) (r : Fin (hubRowCount F h))
    (y : (routedGraph F).Vertex)
    (hadj : (routedGraph F).graph.adj (surfaceToRouted F sep (.hub h r)) y) :
    (∃ j : Fin (hubEdgeCount F h),
      hubInternalDart s h j false ∈ surfaceRow s (.hub h r) ∧
      (surface s).mate (hubInternalDart s h j false) ∈ surfaceRow s (.hub h (opDisk_dstRow (hubOp F h) j)) ∧
      y = surfaceToRouted F sep (.hub h (opDisk_dstRow (hubOp F h) j))) ∨
    (∃ i : Fin (slotCount (hubOp F h) + 1),
      hubPortDart s h (dstStub i) ∈ surfaceRow s (.hub h r) ∧
      y = (stepPortMap (Base.base F.length (relayNames F).length n) Base.vertex
            (routedProgram F) sep (hubToOp F h)).point
          ((templateExpansion (hubOp F h)).original (dstStub i))) := by
  rw [surfaceToRouted_hub_vertex] at hadj
  rcases program_hub_outgoing_cases (Base.base F.length (relayNames F).length n) Base.vertex
      (routedProgram F) sep (hubToOp F h) r y hadj with
    ⟨j, hr, hy⟩ | ⟨i, hr, hy⟩
  · refine Or.inl ⟨j, (hubInternalDart_out_mem_iff s h j r).mpr hr, ?_, ?_⟩
    · rw [surface_mate_hubInternalDart]
      exact (hubInternalDart_in_mem_iff s h j _).mpr rfl
    · rw [surfaceToRouted_hub_vertex]; exact hy
  · exact Or.inr ⟨i, (hubPortDart_mem_row_iff s h (dstStub i) r).mpr hr, hy⟩

end DiceReduction.Plesnik.Layout
