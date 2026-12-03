import DiceReduction.PlesnikGlobalEdgesBase

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation SlotGraph PortGraphs Station

attribute [local irreducible] routedProgram

/-- Arrows outside the interiors of routed hub disks. -/
structure RoutedWireCases (F : Formula n) (R : (routedGraph F).Vertex → (routedGraph F).Vertex → Prop) : Prop where
  polygon (i : RailIndex F) (ord : ∀ c, railAt F i ≠ .clause c) (top : Bool)
      (k : Fin (((formulaPage F top).block i).length + 1)) :
      R (routedRailSegmentSource F i ord top k).1 (routedRailSegmentTarget F i ord top k)
  spine (i : RailIndex F) : R
      ((routedGraph F).original (railEnds (railAt F i)).2.emit)
      ((routedGraph F).original (railEnds (railAt F (spineNext i))).1.emit)
  clause (c : Fin F.length) (u : Fin 24) (b : Bool)
      (live : ThreeOr.clauseStation.enabled u b = true) (internal : u ≠ 17)
      (ordinary : b = true ∨ (u ≠ 0 ∧ u ≠ 8 ∧ u ≠ 16)) :
      R ((routedGraph F).original (RailVertex.clause (F := F) c u).emit)
        ((routedGraph F).original (RailVertex.clause (F := F) c (ThreeOr.clauseStation.dest u b)).emit)
  bypassEntry (c : Fin F.length) (j : Fin 3) : R
      ((routedGraph F).original (RailVertex.clause (F := F) c (bypassSource j)).emit)
      (routedHitAttachment F (armHit F (.slab (firstCol F) (c, j) false))).entry
  bypassExit (c : Fin F.length) (j : Fin 3) : R
      (routedHitAttachment F (armHit F (.slab (firstCol F) (c, j) false))).exit.1
      ((routedGraph F).original (RailVertex.clause (F := F) c (bypassTarget j)).emit)

variable {F : Formula n} {R : (routedGraph F).Vertex → (routedGraph F).Vertex → Prop}

theorem hit_exit_wire (s : SpokeData F) (w : RoutedWireCases F R) (hit : SlotHit (routedProgram F)) :
    R (routedHitAttachment F hit).exit.1
      ((routedGraph F).graph.dest (routedHitAttachment F hit).exit.1 (routedHitAttachment F hit).exit.2) := by
  let t := patchSlots ((routedProgram F).get hit.index) hit.port
  have hmemHits : hit ∈ routedHits F t := (routedHits_mem_iff F t hit).mpr rfl
  rcases classify_slot F t with ⟨c, j, ht⟩ | ⟨c, j, ht⟩ | ⟨rIdx, ord, top, ht⟩
  · rw [ht] at hmemHits
    obtain ⟨hByp, _, _, _, _, hExitDest, _⟩ := routed_clause_bypass_bridge F s c j
    rw [hByp] at hmemHits
    have hEqHit : hit = armHit F (.slab (firstCol F) (c, j) false) := List.mem_singleton.mp hmemHits
    rw [hEqHit, hExitDest]
    exact w.bypassExit c j
  · rw [ht, routedHits_clause_inner F c j] at hmemHits
    cases hmemHits
  · rw [ht] at hmemHits
    have hmemRev : hit ∈ (routedHits F (railSlot F top (railAt F rIdx) ord)).reverse :=
      List.mem_reverse.mpr hmemHits
    rw [routed_polygon_hits_eq F rIdx ord top] at hmemRev
    obtain ⟨site, hsiteMem, hsiteEq⟩ := List.mem_map.mp hmemRev
    obtain ⟨m, hmLt, hmEq⟩ :=  List.getElem_of_mem (l := (formulaPage F top).block rIdx) hsiteMem
    let mIdx : SideIndex F rIdx top := ⟨m, hmLt⟩
    have hHitEq : hit = armHit F (armIdVal (armName F rIdx top mIdx)) := by
      rw [← hsiteEq, armIdVal_armName]
      exact congrArg (fun x : SiteOn F top => armHit F x.val) hmEq.symm
    let k : Fin (((formulaPage F top).block rIdx).length + 1) :=
      ⟨m + 1, Nat.add_lt_add_right hmLt 1⟩
    have hSegSrc : routedRailSegmentSource F rIdx ord top k = (routedHitAttachment F hit).exit := by
      rw [routedRailSegmentSource, dif_neg (show k.val ≠ 0 by simp [k]), hHitEq]
      rfl
    obtain ⟨_, hSegDest, _⟩ := routed_polygon_slot_bridge F s rIdx ord top k
    rw [hSegSrc] at hSegDest
    rw [hSegDest]
    simpa only [hSegSrc] using (w.polygon rIdx ord top k)

private theorem ordinary_rail_wire (s : SpokeData F) (w : RoutedWireCases F R)
    (r : Rail F) (ord : ∀ c, r ≠ .clause c) (endpoint : Fin 2)
    (rv : RailVertex F) (hrv : rv = if endpoint.val = 0 then railEntry F r ord else railExit F r ord)
    (sv : (routedGraph F).Vertex)
    (hadj : (routedGraph F).graph.adj ((routedGraph F).original rv.emit) sv) :
    R ((routedGraph F).original rv.emit) sv := by
  let i := railIndex F r
  have eqv : railAt F i = r := railAt_index F r
  have ordI : ∀ c, railAt F i ≠ .clause c := fun c h => ord c (eqv.symm.trans h)
  obtain ⟨b, hen, hdst⟩ := hadj
  rcases (by decide : ∀ e : Fin 2, e = 0 ∨ e = 1) endpoint with rfl | rfl
  · simp only [Fin.val_zero, ↓reduceIte] at hrv
    subst hrv
    obtain ⟨top, htop⟩ := ordinary_slot_top F (railAt F i) ordI b
    have hEntryEq : railEntry F (railAt F i) ordI = railEntry F r ord := by
      clear htop
      revert ordI
      rw [eqv]
      intro _
      rfl
    let k0 : Fin (((formulaPage F top).block i).length + 1) := ⟨0, Nat.zero_lt_succ _⟩
    obtain ⟨_, hSegDest, _⟩ := routed_polygon_slot_bridge F s i ordI top k0
    have hSegSrc : routedRailSegmentSource F i ordI top k0 =
        ((routedGraph F).original (railEntry F r ord).emit, b) := by
      simp only [routedRailSegmentSource, k0, ↓reduceDIte, hEntryEq, htop]
    rw [hSegSrc] at hSegDest
    rw [hdst.symm.trans hSegDest]
    simpa only [hSegSrc] using (w.polygon i ordI top k0)
  · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at hrv
    subst hrv
    cases b with
    | true =>
      have hExit := routed_spine_exit F r
      rw [railEnds_exit_ordinary F r ord] at hExit
      rw [hExit] at hen
      cases hen
    | false =>
      have hExitEq : railExit F r ord = (railEnds (railAt F i)).2 := by
        rw [eqv, railEnds_exit_ordinary F r ord]
      rw [hExitEq] at hdst ⊢
      rw [hdst.symm.trans (routed_spine_dest F i)]
      exact w.spine i

/-- Cover every directed edge leaving a base/rail vertex `(.rail rv)` in `(routedGraph F).graph`. -/
theorem rail_outgoing_wire (s : SpokeData F) (w : RoutedWireCases F R)
    (rv : RailVertex F) (sv : (routedGraph F).Vertex)
    (hadj : (routedGraph F).graph.adj ((routedGraph F).original rv.emit) sv) :
    R ((routedGraph F).original rv.emit) sv := by
  cases rv with
  | clause c u =>
    obtain ⟨b, hen, hdst⟩ := hadj
    by_cases h17 : u = 17
    · subst h17
      cases b with
      | true =>
        have hExit := routed_spine_exit F (.clause c)
        exact Bool.noConfusion (hen.symm.trans hExit)
      | false =>
        let i := railIndex F (.clause c)
        have eqv : railAt F i = .clause c := railAt_index F (.clause c)
        have hEnd : RailVertex.clause (F := F) c 17 = (railEnds (railAt F i)).2 := by
          rw [eqv]; rfl
        rw [hEnd] at hdst ⊢
        rw [hdst.symm.trans (routed_spine_dest F i)]
        exact w.spine i
    · by_cases hord : b = true ∨ (u ≠ 0 ∧ u ≠ 8 ∧ u ≠ 16)
      · have hben : (routedBase F).enabled (RailVertex.clause (F := F) c u).emit b = true := by
          exact (program_enabled (routedBase F) Base.vertex (routedProgram F)
            ((RailVertex.clause (F := F) c u).emit, b)).symm.trans hen
        have hlive : ThreeOr.clauseStation.enabled u b = true := by
          rw [← (clause_base_slot F c u b h17).1]
          exact hben
        have hclDst := routed_clause_dest F c u b hlive h17 hord
        rw [hdst.symm.trans hclDst]
        exact w.clause c u b hlive h17 hord
      · have hbFalse : b = false := by
          cases b with
          | true => exact False.elim (hord (Or.inl rfl))
          | false => rfl
        subst hbFalse
        have hSite : ∃ j : Fin 3, u = bypassSource j := by
          by_cases h0 : u = 0
          · exact ⟨0, h0⟩
          · by_cases h8 : u = 8
            · exact ⟨1, h8⟩
            · by_cases h16 : u = 16
              · exact ⟨2, h16⟩
              · exact False.elim (hord (Or.inr ⟨h0, h8, h16⟩))
        obtain ⟨j, rfl⟩ := hSite
        obtain ⟨_, _, _, hBypDest, _, _, _⟩ := routed_clause_bypass_bridge F s c j
        rw [hdst.symm.trans hBypDest]
        exact w.bypassEntry c j
  | relay j o endpoint =>
    exact ordinary_rail_wire s w (.relay j o) (fun _ h => by cases h) endpoint
      (.relay j o endpoint) (by rcases (by decide : ∀ e : Fin 2, e = 0 ∨ e = 1) endpoint with rfl | rfl <;> rfl)
      sv hadj
  | «variable» x val endpoint =>
    exact ordinary_rail_wire s w (.variable x val) (fun _ h => by cases h) endpoint
      (.variable x val endpoint) (by rcases (by decide : ∀ e : Fin 2, e = 0 ∨ e = 1) endpoint with rfl | rfl <;> rfl)
      sv hadj
  | spare val endpoint =>
    exact ordinary_rail_wire s w (.spare val) (fun _ h => by cases h) endpoint
      (.spare val endpoint) (by rcases (by decide : ∀ e : Fin 2, e = 0 ∨ e = 1) endpoint with rfl | rfl <;> rfl)
      sv hadj

end DiceReduction.Plesnik.Layout
