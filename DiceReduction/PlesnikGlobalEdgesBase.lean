import DiceReduction.PlesnikRoutedHits
import DiceReduction.PlesnikSpineCycle
import DiceReduction.PlesnikClauseArrows

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation SlotGraph PortGraphs Station

private theorem railRow_railEntry_of_rail {F : Formula n} (r : Rail F)
    (ord : ∀ c, r ≠ .clause c) :
    railRow (railEntry F r ord) =
      entranceRow (polygonPlacement F (railIndex F r)
        (fun c eqv => ord c ((railAt_index F r).symm.trans eqv))) := by
  cases r with
  | clause c => exact False.elim (ord c rfl)
  | relay j o => rfl
  | «variable» x b => rfl
  | spare b => rfl

private theorem railRow_railExit_of_rail {F : Formula n} (r : Rail F)
    (ord : ∀ c, r ≠ .clause c) :
    railRow (railExit F r ord) =
      exitRow (polygonPlacement F (railIndex F r)
        (fun c eqv => ord c ((railAt_index F r).symm.trans eqv))) := by
  cases r with
  | clause c => exact False.elim (ord c rfl)
  | relay j o => rfl
  | «variable» x b => rfl
  | spare b => rfl

private theorem entranceRow_congr {F : Formula n} {i₁ i₂ : RailIndex F} (hi : i₁ = i₂)
    (ord₁ : ∀ c, railAt F i₁ ≠ .clause c) (ord₂ : ∀ c, railAt F i₂ ≠ .clause c) :
    entranceRow (polygonPlacement F i₁ ord₁) = entranceRow (polygonPlacement F i₂ ord₂) := by
  subst hi; rfl

private theorem exitRow_congr {F : Formula n} {i₁ i₂ : RailIndex F} (hi : i₁ = i₂)
    (ord₁ : ∀ c, railAt F i₁ ≠ .clause c) (ord₂ : ∀ c, railAt F i₂ ≠ .clause c) :
    exitRow (polygonPlacement F i₁ ord₁) = exitRow (polygonPlacement F i₂ ord₂) := by
  subst hi; rfl

theorem railRow_railEntry {F : Formula n} (i : RailIndex F)
    (ord : ∀ c, railAt F i ≠ .clause c) :
    railRow (railEntry F (railAt F i) ord) = entranceRow (polygonPlacement F i ord) :=
  (railRow_railEntry_of_rail (railAt F i) ord).trans (entranceRow_congr (railIndex_at F i) _ ord)

theorem railRow_railExit {F : Formula n} (i : RailIndex F)
    (ord : ∀ c, railAt F i ≠ .clause c) :
    railRow (railExit F (railAt F i) ord) = exitRow (polygonPlacement F i ord) :=
  (railRow_railExit_of_rail (railAt F i) ord).trans (exitRow_congr (railIndex_at F i) _ ord)

private theorem armIdVal_eq_armVal {F : Formula n} (a : ArmId F) : armIdVal a = armVal a := rfl

theorem slotSourceDart_armName {F : Formula n} (s : SpokeData F) (i : RailIndex F)
    (top : Bool) (m : SideIndex F i top) :
    slotSourceDart s.spokes (armIdVal (armName F i top m)) =
      if top then s.spokes.last (armName F i top m) else s.spokes.first (armName F i top m) := by
  rw [armIdVal_eq_armVal, slotSourceDart, armVal_top, armId_armVal]
  cases top <;> rfl

theorem slotDestDart_armName {F : Formula n} (s : SpokeData F) (i : RailIndex F)
    (top : Bool) (m : SideIndex F i top) :
    slotDestDart s.spokes (armIdVal (armName F i top m)) =
      if top then s.spokes.first (armName F i top m) else s.spokes.last (armName F i top m) := by
  rw [armIdVal_eq_armVal, slotDestDart, armVal_top, armId_armVal]
  cases top <;> rfl


theorem clause_bypass_stubs (F : Formula n) (s : SpokeData F)
    (c : Fin F.length) (j : Fin 3) :
    let i := railIndex F (.clause c)
    let w := clausePlacement F i (railAt_index F (.clause c))
    let a0 : Arm F := .slab (firstCol F) (c, j) false
    a0.top = true ∧
    s.spokes.first (armId a0) = .inr ⟨i, w.seg (clauseFirst j)⟩ ∧
    s.spokes.last (armId a0) = .inr ⟨i, w.seg (clauseLast j)⟩ ∧
    (surface s).mate (.inl (s.spokes.last (armId a0))) ∈ (railRow (.clause c (bypassSource j))).map Sum.inl ∧
    (surface s).mate (.inl (s.spokes.first (armId a0))) ∈ (railRow (.clause c (bypassTarget j))).map Sum.inl := by
  dsimp only
  let i := railIndex F (.clause c)
  have eqv := railAt_index F (.clause c)
  let w := clausePlacement F i eqv
  let a0 : Arm F := .slab (firstCol F) (c, j) false
  have names := page_block_values F true i
  change ((formulaPage F true).block i).map Subtype.val = stationArms F true (railAt F i) at names
  rw [show railAt F i = .clause c from eqv] at names
  simp only [stationArms, if_true] at names
  have len := congrArg List.length names
  simp only [List.length_map, List.length_finRange] at len
  let a : SiteOn F true := ((formulaPage F true).block i).get (j.cast len.symm)
  have small : j.val < ((formulaPage F true).block i).length := by rw [len]; exact j.isLt
  have val := congrArg (fun xs : List (Arm F) => xs[j.val]?) names
  have haVal : a.val = a0 := by
    simpa [a, a0, List.getElem?_map, List.getElem?_eq_getElem, small, j.isLt] using val
  have htop : a0.top = true := by
    rw [← haVal]
    exact (arm_on_page a.val true).mp a.property
  have harmId : armId a0 = .inl a := by
    rw [← haVal]
    exact armId_armVal (.inl a)
  have hsite : labelOld ((portRow F i).get ((clauseSocket j).cast w.width.symm)) =
      .inr (.inl a, true) := by
    have socket := top_socket F i (j.cast len.symm)
    have width := w.width
    have lt : j.val + 1 < (portRow F i).length := by rw [width]; omega
    change (portRow F i)[j.val + 1]? = some (.topSite a) at socket
    have hit : (portRow F i)[j.val + 1] = .topSite a :=
      Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans socket)
    change labelOld ((portRow F i)[j.val + 1]) = _
    rw [hit]; rfl
  obtain ⟨hfirst, hlast⟩ := clause_stubs s i eqv j (.inl a) w hsite
  obtain ⟨hmSrc, hmDst⟩ := clause_bypass s i eqv j (.inl a) w hsite
  rw [harmId]
  exact ⟨htop, hfirst, hlast, hmSrc, hmDst⟩


private theorem routed_dest_of_numbered (F : Formula n) (u v : RailVertex F) (b : Bool)
    (h : (numberedGraph F).dest (originalNumber F u) b = originalNumber F v) :
    (routedGraph F).graph.dest ((routedGraph F).original u.emit) b = (routedGraph F).original v.emit := by
  have hdec := congrArg (numbering F).decode h
  simpa [numberedGraph, Numbering.renumber, originalNumber, (numbering F).left] using hdec

theorem routed_spine_dest (F : Formula n) (i : RailIndex F) :
    (routedGraph F).graph.dest ((routedGraph F).original (railEnds (railAt F i)).2.emit) false =
      (routedGraph F).original (railEnds (railAt F (spineNext i))).1.emit :=
  routed_dest_of_numbered F _ _ false (numbered_spine_link F i).2

theorem routed_clause_dest (F : Formula n) (c : Fin F.length) (u : Fin 24) (b : Bool)
    (live : ThreeOr.clauseStation.enabled u b = true) (internal : u ≠ 17)
    (ordinary : b = true ∨ (u ≠ 0 ∧ u ≠ 8 ∧ u ≠ 16)) :
    (routedGraph F).graph.dest ((routedGraph F).original (RailVertex.clause c u).emit) b =
      (routedGraph F).original (RailVertex.clause c (ThreeOr.clauseStation.dest u b)).emit :=
  routed_dest_of_numbered F _ _ b (numbered_clause_arc F c u b live internal ordinary).2


theorem classify_slot (F : Formula n) (t : Tag (Name F)) :
    (∃ c j, t = (.literal c j, false)) ∨
    (∃ c j, t = (.literal c j, true)) ∨
    (∃ (i : RailIndex F) (ord : ∀ c, railAt F i ≠ .clause c) (top : Bool),
      t = railSlot F top (railAt F i) ord) := by
  rcases t with ⟨u, b⟩
  cases u with
  | literal c j =>
    cases b with
    | false => exact Or.inl ⟨c, j, rfl⟩
    | true => exact Or.inr (Or.inl ⟨c, j, rfl⟩)
  | relay idx =>
    let p := (relayNames F).get idx
    let i := railIndex F (.relay p.1 p.2)
    have eqv : railAt F i = .relay p.1 p.2 := railAt_index F (.relay p.1 p.2)
    have ord : ∀ c, railAt F i ≠ .clause c := fun c h => by rw [eqv] at h; cases h
    let top := ((p.1.val % 2 == 0) == b)
    refine Or.inr (Or.inr ⟨i, ord, top, ?_⟩)
    have hact : active top p.1 = b := by
      unfold active top
      cases (p.1.val % 2 == 0) <;> cases b <;> rfl
    have hidx : relayId F p.1 p.2 = idx := relay_id_get F idx
    have hr : railSlot F top (railAt F i) ord = (.relay (relayId F p.1 p.2), active top p.1) := by
      revert ord
      rw [eqv]
      intro _
      rfl
    rw [hr, hidx, hact]
  | «variable» x val =>
    let i := railIndex F (.variable x val)
    have eqv : railAt F i = .variable x val := railAt_index F (.variable x val)
    have ord : ∀ c, railAt F i ≠ .clause c := fun c h => by rw [eqv] at h; cases h
    refine Or.inr (Or.inr ⟨i, ord, !b, ?_⟩)
    have hr : railSlot F (!b) (railAt F i) ord = (.variable x val, !(!b)) := by
      revert ord
      rw [eqv]
      intro _
      rfl
    rw [hr, Bool.not_not]
  | spare val =>
    let i := railIndex F (.spare val)
    have eqv : railAt F i = .spare val := railAt_index F (.spare val)
    have ord : ∀ c, railAt F i ≠ .clause c := fun c h => by rw [eqv] at h; cases h
    refine Or.inr (Or.inr ⟨i, ord, !b, ?_⟩)
    have hr : railSlot F (!b) (railAt F i) ord = (.spare val, !(!b)) := by
      revert ord
      rw [eqv]
      intro _
      rfl
    rw [hr, Bool.not_not]


theorem railEnds_exit_ordinary (F : Formula n) (r : Rail F) (ord : ∀ c, r ≠ .clause c) :
    (railEnds r).2 = railExit F r ord := by
  cases r with
  | clause c => exact False.elim (ord c rfl)
  | relay j o => rfl
  | «variable» x val => rfl
  | spare val => rfl

theorem ordinary_slot_top (F : Formula n) (r : Rail F) (ord : ∀ c, r ≠ .clause c) (b : Bool) :
    ∃ top : Bool, (railSlot F top r ord).2 = b := by
  cases r with
  | clause c => exact False.elim (ord c rfl)
  | relay j o =>
    refine ⟨((j.val % 2 == 0) == b), ?_⟩
    change active ((j.val % 2 == 0) == b) j = b
    unfold active
    cases (j.val % 2 == 0) <;> cases b <;> rfl
  | «variable» x val =>
    exact ⟨!b, by simp [railSlot]⟩
  | spare val =>
    exact ⟨!b, by simp [railSlot]⟩

end DiceReduction.Plesnik.Layout
