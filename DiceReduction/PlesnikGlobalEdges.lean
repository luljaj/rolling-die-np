import DiceReduction.PlesnikArcWitnesses
import DiceReduction.PlesnikDartOrientation
import DiceReduction.PlesnikHubVertices
import DiceReduction.PlesnikGlobalEdgesWires

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation SlotGraph PortGraphs Station

attribute [local irreducible] routedProgram

set_option maxHeartbeats 2000000

/-!
# Global Directed Geometric Correspondence (`ArcWitnesses`) on `surface s`

This module integrates:
- the full vertex/row census (`PlesnikHubVertices`, `PlesnikBodyRows`),
- the global dart orientation (`PlesnikDartOrientation`, `PlesnikSurfaceOrientation`),
- the spine cycle (`PlesnikSpineCycle`),
- ordinary internal clause arrows (`PlesnikClauseArrows`),
- internal hub edges and boundary port darts (`PlesnikHubVertices`), and
- routed slot chains for ordinary rails and clause bypasses
  (`PlesnikRoutedHits`, `PlesnikPolygonChains`, `PlesnikPlacedStations`)

to construct an unconditional

  `ArcWitnesses (surface s) (Degree.incidence F (fun _ => false) (fun _ => false))`

for every 3-CNF formula `F : Formula n` and every `s : SpokeData F`, and derives
the unconditional general board reduction theorem `board_of_formula`.
-/

/-! ### Unconditional row census indexed by `Fin (numbering F).size` -/

/-- The physical rotation row of `surface s` indexed directly by numbered vertex `i`. -/
def surfaceRowFin {F : Formula n} (s : SpokeData F) (i : Fin (numbering F).size) :
    List (SurfaceDart s) :=
  surfaceRow s (finToSurface F (routedProgram_mapped_separated F) i)

theorem surface_rings_perm (F : Formula n) (s : SpokeData F) :
    (surface s).rings.Perm ((List.finRange (numbering F).size).map (surfaceRowFin s)) :=
  surface_rings_perm_fin s (routedProgram_mapped_separated F)

private theorem numbered_adj_iff_routed (F : Formula n) (u v : Fin (numbering F).size) :
    (numberedGraph F).adj u v ↔
      (routedGraph F).graph.adj
        (surfaceToRouted F (routedProgram_mapped_separated F) (finToSurface F (routedProgram_mapped_separated F) u))
        (surfaceToRouted F (routedProgram_mapped_separated F) (finToSurface F (routedProgram_mapped_separated F) v)) := by
  let sep := routedProgram_mapped_separated F
  have decode (i : Fin (numbering F).size) :
      surfaceToRouted F sep (finToSurface F sep i) = (numbering F).decode i :=
    surfaceToRouted_routedToSurface F sep _
  rw [decode u, decode v]
  constructor
  · rintro ⟨b, en, dst⟩
    refine ⟨b, en, ?_⟩
    exact ((numbering F).left _).symm.trans (congrArg (numbering F).decode dst)
  · rintro ⟨b, en, dst⟩
    exact ⟨b, en, (congrArg (numbering F).encode dst).trans ((numbering F).right v)⟩

/-! ### Aligning `SlotHit` / `routedHitAttachment` with `SurfaceVertex` and `hubPortDart` -/

/-- Geometric hub index corresponding to a program hit. -/
def hitHub {F : Formula n} (hit : SlotHit (routedProgram F)) : HubIndex F :=
  opToHub F hit.index

/-- Template port index on `hubOp F (hitHub hit)` corresponding to a program hit. -/
def hitPort {F : Formula n} (hit : SlotHit (routedProgram F)) :
    Fin (slotCount (hubOp F (hitHub hit)) + 1) :=
  hit.port.cast (by unfold hubOp hitHub; rw [hubToOp_opToHub F hit.index])

private theorem hit_op_eq_aux {F : Formula n} (k₁ k₂ : OpIndex F) (hk : k₁ = k₂)
    (i : Fin (slotCount ((routedProgram F).get k₂) + 1)) :
    (stepPortMap (routedBase F) Base.vertex (routedProgram F) (routedProgram_mapped_separated F) k₁).point
      (entryVertex ((routedProgram F).get k₁) (i.cast (by rw [hk]))) =
    (routedStepPortMap F k₂).point (entryVertex ((routedProgram F).get k₂) i) := by
  subst hk; rfl

private theorem hit_exit_eq_aux {F : Formula n} (k₁ k₂ : OpIndex F) (hk : k₁ = k₂)
    (i : Fin (slotCount ((routedProgram F).get k₂) + 1)) :
    (stepPortMap (routedBase F) Base.vertex (routedProgram F) (routedProgram_mapped_separated F) k₁).point
      (exitSlot ((routedProgram F).get k₁) (i.cast (by rw [hk]))).1 =
    (routedStepPortMap F k₂).point (exitSlot ((routedProgram F).get k₂) i).1 := by
  subst hk; rfl

theorem routedHitAttachment_entry_eq (F : Formula n) (hit : SlotHit (routedProgram F)) :
    (routedHitAttachment F hit).entry =
      surfaceToRouted F (routedProgram_mapped_separated F)
        (.hub (hitHub hit) (opDisk_portRow (hubOp F (hitHub hit)) (srcStub (hitPort hit)))) := by
  rw [surfaceToRouted_hub_srcPort]
  exact (hit_op_eq_aux (hubToOp F (hitHub hit)) hit.index (hubToOp_opToHub F hit.index) hit.port).symm

theorem routedHitAttachment_exit_eq (F : Formula n) (hit : SlotHit (routedProgram F)) :
    (routedHitAttachment F hit).exit.1 =
      surfaceToRouted F (routedProgram_mapped_separated F)
        (.hub (hitHub hit) (opDisk_portRow (hubOp F (hitHub hit)) (dstStub (hitPort hit)))) := by
  rw [surfaceToRouted_hub_dstPort]
  exact (hit_exit_eq_aux (hubToOp F (hitHub hit)) hit.index (hubToOp_opToHub F hit.index) hit.port).symm

private theorem templateArms_hit_eq (F : Formula n) (hit : SlotHit (routedProgram F)) :
    (templateArms (scheduledAt F (hubToOp F (hitHub hit))))[(hitPort hit).val]'(by
      rw [templateArms_length]; exact (hitPort hit).isLt) = hitArm F hit := by
  have h1 : hubToOp F (hitHub hit) = hit.index := hubToOp_opToHub F hit.index
  have h2 : (hitPort hit).val = hit.port.val := rfl
  unfold hitArm
  have hsched : scheduledAt F (hubToOp F (hitHub hit)) = scheduledAtOp F hit.index := by
    rw [h1, scheduledAtOp_eq_scheduledAt]
  have hta : templateArms (scheduledAt F (hubToOp F (hitHub hit))) =
      routedTemplateArms (scheduledAtOp F hit.index) := by
    rw [hsched, routedTemplateArms_eq_templateArms]
  simp only [hta, h2]

theorem hubPortDart_hit_src (F : Formula n) (s : SpokeData F) (hit : SlotHit (routedProgram F)) :
    hubPortDart s (hitHub hit) (srcStub (hitPort hit)) =
      Sum.inl (slotSourceDart s.spokes (hitArm F hit)) := by
  rw [hubPortDart_src_eq, templateArms_hit_eq]

theorem hubPortDart_hit_dst (F : Formula n) (s : SpokeData F) (hit : SlotHit (routedProgram F)) :
    hubPortDart s (hitHub hit) (dstStub (hitPort hit)) =
      Sum.inl (slotDestDart s.spokes (hitArm F hit)) := by
  rw [hubPortDart_dst_eq, templateArms_hit_eq]

theorem slotSourceDart_mem_entry_row (F : Formula n) (s : SpokeData F) (a : Arm F) :
    Sum.inl (slotSourceDart s.spokes a) ∈
      surfaceRow s (routedToSurface F (routedProgram_mapped_separated F) (routedHitAttachment F (armHit F a)).entry) := by
  rw [routedHitAttachment_entry_eq, routedToSurface_surfaceToRouted]
  have hmem : hubPortDart s (hitHub (armHit F a)) (srcStub (hitPort (armHit F a))) ∈
      surfaceRow s (.hub (hitHub (armHit F a))
        (opDisk_portRow (hubOp F (hitHub (armHit F a))) (srcStub (hitPort (armHit F a))))) :=
    (hubPortDart_mem_row_iff s _ _ _).mpr rfl
  rwa [hubPortDart_hit_src, hitArm_armHit] at hmem

theorem slotDestDart_mem_exit_row (F : Formula n) (s : SpokeData F) (a : Arm F) :
    Sum.inl (slotDestDart s.spokes a) ∈
      surfaceRow s (routedToSurface F (routedProgram_mapped_separated F) (routedHitAttachment F (armHit F a)).exit.1) := by
  rw [routedHitAttachment_exit_eq, routedToSurface_surfaceToRouted]
  have hmem : hubPortDart s (hitHub (armHit F a)) (dstStub (hitPort (armHit F a))) ∈
      surfaceRow s (.hub (hitHub (armHit F a))
        (opDisk_portRow (hubOp F (hitHub (armHit F a))) (dstStub (hitPort (armHit F a))))) :=
    (hubPortDart_mem_row_iff s _ _ _).mpr rfl
  rwa [hubPortDart_hit_dst, hitArm_armHit] at hmem

/-! ### Ordinary rail entry/exit rows and polygon slot chain witnesses -/

private theorem routedToSurface_original (F : Formula n) (rv : RailVertex F) :
    routedToSurface F (routedProgram_mapped_separated F) ((routedGraph F).original rv.emit) = .rail rv := by
  change routedToSurface F (routedProgram_mapped_separated F) (surfaceToRouted F (routedProgram_mapped_separated F) (.rail rv)) = .rail rv
  exact routedToSurface_surfaceToRouted F (routedProgram_mapped_separated F) (.rail rv)

/-- Every segment of any ordinary rail's upper or lower slot chain has an oriented
witness dart in `surface s` connecting the corresponding two `SurfaceVertex` rows. -/
theorem polygon_segment_witness (F : Formula n) (s : SpokeData F) (i : RailIndex F)
    (ord : ∀ c, railAt F i ≠ .clause c) (top : Bool)
    (k : Fin (((formulaPage F top).block i).length + 1)) :
    let w := polygonPlacement F i ord
    Sum.inl (segmentSource s i w top k) ∈
      surfaceRow s (routedToSurface F (routedProgram_mapped_separated F) (routedRailSegmentSource F i ord top k).1) ∧
    (surface s).mate (Sum.inl (segmentSource s i w top k)) ∈
      surfaceRow s (routedToSurface F (routedProgram_mapped_separated F) (routedRailSegmentTarget F i ord top k)) ∧
    surfaceOut s (Sum.inl (segmentSource s i w top k)) = true := by
  let w := polygonPlacement F i ord
  refine ⟨?_, ?_, source_polarity s i ord top k⟩
  · unfold segmentSource routedRailSegmentSource
    by_cases hz : k.val = 0
    · simp only [hz, ↓reduceDIte]
      rw [routedToSurface_original]
      change Sum.inl _ ∈ (railRow (railEntry F (railAt F i) ord)).map Sum.inl
      rw [railRow_railEntry i ord]
      apply List.mem_map.mpr
      cases top with
      | true => exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
      | false => exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
    · simp only [hz, ↓reduceDIte]
      let m : SideIndex F i top := ⟨k.val - 1, by have := k.isLt; omega⟩
      have hmem := slotDestDart_mem_exit_row F s (armIdVal (armName F i top m))
      rwa [slotDestDart_armName] at hmem
  · rw [polygon_slot_chain s i ord top k w]
    unfold segmentTarget routedRailSegmentTarget
    by_cases hlive : k.val < ((formulaPage F top).block i).length
    · simp only [hlive, ↓reduceDIte]
      let m : SideIndex F i top := ⟨k.val, hlive⟩
      have hmem := slotSourceDart_mem_entry_row F s (armIdVal (armName F i top m))
      rwa [slotSourceDart_armName] at hmem
    · simp only [hlive, ↓reduceDIte]
      rw [routedToSurface_original]
      change Sum.inl _ ∈ (railRow (railExit F (railAt F i) ord)).map Sum.inl
      rw [railRow_railExit i ord]
      apply List.mem_map.mpr
      cases top with
      | true => exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
      | false => exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩

/-! ### Clause bypass stubs, orientation, and oriented internal clause arrows -/

private theorem clause_bypass_enter_witness (F : Formula n) (s : SpokeData F)
    (c : Fin F.length) (j : Fin 3) :
    let hBypass := armHit F (.slab (firstCol F) (c, j) false)
    ∃ d ∈ surfaceRow s (.rail (.clause c (bypassSource j))),
      (surface s).mate d ∈ surfaceRow s (routedToSurface F (routedProgram_mapped_separated F) (routedHitAttachment F hBypass).entry) ∧
      surfaceOut s d = true := by
  dsimp only
  let i := railIndex F (.clause c)
  have eqv := railAt_index F (.clause c)
  let a0 : Arm F := .slab (firstCol F) (c, j) false
  obtain ⟨htop, _, hlast, hmSrc, _⟩ := clause_bypass_stubs F s c j
  refine ⟨(surface s).mate (.inl (s.spokes.last (armId a0))), hmSrc, ?_, ?_⟩
  · rw [(surface_sphere s).inverse]
    have hmem := slotSourceDart_mem_entry_row F s a0
    simpa [slotSourceDart, htop] using hmem
  · rw [surface_mate_polarity]
    change (!(realOut F (s.spokes.last (armId a0)))) = true
    rw [hlast]
    change (!(segmentOut F i ((clausePlacement F i eqv).seg (clauseLast j)))) = true
    rw [clause_out i eqv]
    rfl

private theorem clause_bypass_exit_witness (F : Formula n) (s : SpokeData F)
    (c : Fin F.length) (j : Fin 3) :
    let hBypass := armHit F (.slab (firstCol F) (c, j) false)
    ∃ d ∈ surfaceRow s (routedToSurface F (routedProgram_mapped_separated F) (routedHitAttachment F hBypass).exit.1),
      (surface s).mate d ∈ surfaceRow s (.rail (.clause c (bypassTarget j))) ∧
      surfaceOut s d = true := by
  dsimp only
  let i := railIndex F (.clause c)
  have eqv := railAt_index F (.clause c)
  let a0 : Arm F := .slab (firstCol F) (c, j) false
  obtain ⟨htop, hfirst, _, _, hmDst⟩ := clause_bypass_stubs F s c j
  refine ⟨.inl (s.spokes.first (armId a0)), ?_, hmDst, ?_⟩
  · have hmem := slotDestDart_mem_exit_row F s a0
    simpa [slotDestDart, htop] using hmem
  · change realOut F (s.spokes.first (armId a0)) = true
    rw [hfirst]
    exact clause_out i eqv (clauseFirst j)

private theorem clause_internal_arc_witness (F : Formula n) (s : SpokeData F)
    (c : Fin F.length) (u : Fin 24) (b : Bool)
    (live : ThreeOr.clauseStation.enabled u b = true) (internal : u ≠ 17)
    (ordinary : b = true ∨ (u ≠ 0 ∧ u ≠ 8 ∧ u ≠ 16)) :
    ∃ d ∈ surfaceRow s (.rail (.clause c u)),
      (surface s).mate d ∈ surfaceRow s (.rail (.clause c (ThreeOr.clauseStation.dest u b))) ∧
      surfaceOut s d = true := by
  obtain ⟨d, hsrc, hout, hdst⟩ := clause_internal_segment F c u b live internal ordinary
  exact ⟨.inl d, List.mem_map.mpr ⟨d, hsrc, rfl⟩,
    surface_real_mate s d ▸ List.mem_map.mpr ⟨realMate d, hdst, rfl⟩, hout⟩

/-! ### Spine and clause destination extraction on `routedGraph F` -/

private theorem spine_arc_witness (F : Formula n) (s : SpokeData F) (i : RailIndex F) :
    ∃ d ∈ surfaceRow s (.rail (railEnds (railAt F i)).2),
      (surface s).mate d ∈ surfaceRow s (.rail (railEnds (railAt F (spineNext i))).1) ∧
      surfaceOut s d = true := by
  obtain ⟨hsrc, hdst, hmate⟩ := surface_spine_link F s i
  refine ⟨.inl (.inl (i, true)), List.mem_map.mpr ⟨_, hsrc, rfl⟩, ?_, rfl⟩
  rw [hmate]
  exact List.mem_map.mpr ⟨_, hdst, rfl⟩

private def SurfaceArrow {F : Formula n} (s : SpokeData F) (u v : SurfaceVertex F) : Prop :=
  ∃ d ∈ surfaceRow s u, (surface s).mate d ∈ surfaceRow s v ∧ surfaceOut s d = true

private def routedArrow {F : Formula n} (s : SpokeData F) (u v : (routedGraph F).Vertex) : Prop :=
  SurfaceArrow s (routedToSurface F (routedProgram_mapped_separated F) u)
    (routedToSurface F (routedProgram_mapped_separated F) v)

private theorem wire_witnesses (F : Formula n) (s : SpokeData F) :
    RoutedWireCases F (routedArrow s) where
  polygon i ord top k := ⟨_, polygon_segment_witness F s i ord top k⟩
  spine i := by
    unfold routedArrow
    rw [routedToSurface_original, routedToSurface_original]
    exact spine_arc_witness F s i
  clause c u b hlive h17 hord := by
    unfold routedArrow
    rw [routedToSurface_original, routedToSurface_original]
    exact clause_internal_arc_witness F s c u b hlive h17 hord
  bypassEntry c j := by
    unfold routedArrow
    rw [routedToSurface_original]
    exact clause_bypass_enter_witness F s c j
  bypassExit c j := by
    unfold routedArrow
    rw [routedToSurface_original]
    exact clause_bypass_exit_witness F s c j

/-! ### Complete classification of named slots and hub outgoing edges -/

/-- Cover every directed edge leaving a hub vertex `(.hub h r)` in `(routedGraph F).graph`. -/
private theorem hub_outgoing_witness (F : Formula n) (s : SpokeData F)
    (h : HubIndex F) (r : Fin (hubRowCount F h)) (sv : SurfaceVertex F)
    (hadj : (routedGraph F).graph.adj
      (surfaceToRouted F (routedProgram_mapped_separated F) (.hub h r))
      (surfaceToRouted F (routedProgram_mapped_separated F) sv)) :
    ∃ d ∈ surfaceRow s (.hub h r),
      (surface s).mate d ∈ surfaceRow s sv ∧ surfaceOut s d = true := by
  let sep := routedProgram_mapped_separated F
  rcases routed_hub_outgoing_cases s sep h r (surfaceToRouted F sep sv) hadj with
    ⟨j, hsrc, hdst, hyeq⟩ | ⟨i, hportMem, hyeq⟩
  · have hsv : sv = .hub h (opDisk_dstRow (hubOp F h) j) :=
      surfaceToRouted_injective F sep hyeq
    rw [hsv]
    exact ⟨hubInternalDart s h j false, hsrc, hdst, hub_internal_polarity s h j false⟩
  · have hr : r = opDisk_portRow (hubOp F h) (dstStub i) :=
      (hubPortDart_mem_row_iff s h (dstStub i) r).mp hportMem
    subst hr
    let hit : SlotHit (routedProgram F) := ⟨hubToOp F h, i⟩
    have hhit_dst :
        surfaceToRouted F sep sv =
          (routedGraph F).graph.dest (routedHitAttachment F hit).exit.1 (routedHitAttachment F hit).exit.2 := by
      have h1 := routed_stepPortMap_dstStub F hit.index hit.port
      have h2 := routed_stepPortMap_exit_dest F hit.index hit.port
      exact hyeq.trans (h1.trans h2.symm)
    have hrow_eq :
        SurfaceVertex.hub h (opDisk_portRow (hubOp F h) (dstStub i)) =
          routedToSurface F (routedProgram_mapped_separated F) (routedHitAttachment F hit).exit.1 := by
      apply surfaceToRouted_injective F sep
      rw [surfaceToRouted_routedToSurface]
      exact surfaceToRouted_hub_dstPort F sep h i
    have hw := hit_exit_wire s (wire_witnesses F s) hit
    unfold routedArrow at hw
    rw [← hhit_dst, routedToSurface_surfaceToRouted, ← hrow_eq] at hw
    exact hw

private theorem rail_outgoing_witness (F : Formula n) (s : SpokeData F)
    (rv : RailVertex F) (sv : SurfaceVertex F)
    (hadj : (routedGraph F).graph.adj
      (surfaceToRouted F (routedProgram_mapped_separated F) (.rail rv))
      (surfaceToRouted F (routedProgram_mapped_separated F) sv)) :
    SurfaceArrow s (.rail rv) sv := by
  let sep := routedProgram_mapped_separated F
  have hw := rail_outgoing_wire s (wire_witnesses F s) rv (surfaceToRouted F sep sv) hadj
  unfold routedArrow at hw
  rw [routedToSurface_original, routedToSurface_surfaceToRouted] at hw
  exact hw

/-! ### Global directed arc witnesses and unconditional board reduction -/

theorem surface_covers (F : Formula n) (s : SpokeData F) (u v : Fin (numbering F).size)
    (h : (Degree.incidence F (fun _ => false) (fun _ => false)).relation u v) :
    ∃ d ∈ surfaceRowFin s u,
      (surface s).mate d ∈ surfaceRowFin s v ∧
      surfaceOut s d = true ∧
      surfaceOut s ((surface s).mate d) = false := by
  have hadjNum : (numberedGraph F).adj u v :=
    (Degree.incidence_mem F (fun _ => false) (fun _ => false) u v).mp h
  have hadj := (numbered_adj_iff_routed F u v).mp hadjNum
  have hcov : ∃ d ∈ surfaceRow s (finToSurface F (routedProgram_mapped_separated F) u),
      (surface s).mate d ∈ surfaceRow s (finToSurface F (routedProgram_mapped_separated F) v) ∧ surfaceOut s d = true := by
    cases hu : finToSurface F (routedProgram_mapped_separated F) u with
    | rail rv =>
      rw [hu] at hadj
      exact rail_outgoing_witness F s rv (finToSurface F (routedProgram_mapped_separated F) v) hadj
    | hub gh r =>
      rw [hu] at hadj
      exact hub_outgoing_witness F s gh r (finToSurface F (routedProgram_mapped_separated F) v) hadj
  obtain ⟨d, hdu, hdv, hout⟩ := hcov
  exact ⟨d, hdu, hdv, hout, by rw [surface_mate_polarity, hout]; rfl⟩

/-- Complete, unconditional directed geometric arc witnesses identifying every
edge of `Degree.incidence F (fun _ => false) (fun _ => false)` with an oriented
mated dart pair on the spherical map `surface s`. -/
def surfaceArcWitnesses (F : Formula n) (s : SpokeData F) :
    ArcWitnesses (surface s) (Degree.incidence F (fun _ => false) (fun _ => false)) where
  row := surfaceRowFin s
  rows := surface_rings_perm F s
  outgoing := surfaceOut s
  covers := surface_covers F s

/-- Unconditional general board reduction for every 3-CNF formula `F : Formula n`:
produces a binary board realizing `∃ a, satisfies a F` in both the unmarked
board language and every standard marked face variant. -/
theorem board_of_formula (F : Formula n) :
    ∃ b, (Encoding.language (Encoding.input b) ↔ ∃ a, satisfies a F) ∧
      ∀ p : InitialFaces, ∀ h : p.standard, ∀ fixed : Bool,
        Verifier.markedLanguage p fixed (Encoding.input (p.board h b)) ↔ ∃ a, satisfies a F := by
  obtain ⟨s⟩ := has_spokes F
  exact board_of_surface_arrows F s (surfaceArcWitnesses F s)

end DiceReduction.Plesnik.Layout
