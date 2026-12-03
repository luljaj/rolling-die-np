import DiceReduction.PlesnikRoutedHitsCore
import DiceReduction.PlesnikPolygonChains
import DiceReduction.PlesnikHubBijection
import DiceReduction.PlesnikLineEdges

namespace DiceReduction.Plesnik.Layout
open Graph.Rotation SlotGraph PortGraphs Station

attribute [local irreducible] routedProgram

/-!
# Bridge Between `routedGraph` Program Slot Chains and Surface Polygon / Clause Chains

This module links `PlesnikProgramChains.program_slot_chain` (specialized unconditionally
to `routedGraph F` in `PlesnikRoutedHitsCore`) with `PlesnikPolygonChains.polygon_slot_chain`
and `PlesnikPlacedStations.actual_clause_bypass`:

1. Computes the exact `Base.base` source vertex, enabled flag, and destination vertex
   (`RailVertex.emit`) for every `railSlot F top r ordinary` and every clause bypass
   `(.literal c j, false)`.
2. Matches `(routedHits F (railSlot F top (railAt F i) ordinary)).reverse` elementwise
   with `(formulaPage F top).block i` and `armName F i top`, across all ordinary rail
   families (upper/lower, even/odd relay including `lastCol`, unused & repeated literal,
   and spare).
3. Establishes `routed_polygon_slot_bridge`: for every `F`, `s : SpokeData F`, ordinary
   `i : RailIndex F`, `top : Bool`, and segment index `k : Fin (((formulaPage F top).block i).length + 1)`,
   the `k`-th enabled directed edge of the `routedGraph` slot chain aligns identically with
   the `k`-th mated segment of `polygon_slot_chain` on `surface s`, with no separation
   or ordering hypotheses.
4. Establishes `routed_clause_bypass_bridge`: for every `F`, `s : SpokeData F`, clause `c`,
   and literal position `j : Fin 3`, the unique hit on `(.literal c j, false)` splits the
   bypass edge `bypassSource j → bypassTarget j` into two enabled arcs matching
   `actual_clause_bypass F s c j`, while `(.literal c j, true)` is untouched.
-/

/-! ### Exact `Base.base` endpoints via `RailVertex.emit` -/

/-- Entry `RailVertex` of any ordinary (non-clause) rail station. -/
def railEntry (F : Formula n) : (r : Rail F) → (∀ c, r ≠ .clause c) → RailVertex F
  | .clause c, h => False.elim (h c rfl)
  | .relay j o, _ => .relay j o 0
  | .variable x b, _ => .variable x b 0
  | .spare b, _ => .spare b 0

/-- Exit `RailVertex` of any ordinary (non-clause) rail station. -/
def railExit (F : Formula n) : (r : Rail F) → (∀ c, r ≠ .clause c) → RailVertex F
  | .clause c, h => False.elim (h c rfl)
  | .relay j o, _ => .relay j o 1
  | .variable x b, _ => .variable x b 1
  | .spare b, _ => .spare b 1

private theorem line_exit [DecidableEq V] (a : Station V) (b : Station W) (k : Nat) :
    (Station.line a b k).exit = Station.atTail k b.exit := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Sum.inr ih

private theorem atCell_ne_atTail {V W : Type} (k : Nat) (i : Fin k) (x : V) (y : W) :
    Station.atCell k i x ≠ Station.atTail k y := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    exact Fin.cases (fun h => Sum.noConfusion h) (fun j h => ih j (Sum.inr.inj h)) i

private theorem atTail_inj {V W : Type} (k : Nat) {x y : W}
    (h : Station.atTail (V := V) k x = Station.atTail k y) : x = y := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Sum.inr.inj h)

private theorem varPair_enabled (b s : Bool) : Base.varPair.enabled (Base.pairSite b) s = true := by
  cases b <;> cases s <;> decide

private theorem varPair_dest (b s : Bool) : Base.varPair.dest (Base.pairSite b) s = choosePair b 1 := by
  cases b <;> cases s <;> decide

private theorem varPair_pairSite_ne_exit (b : Bool) : Base.pairSite b ≠ Base.varPair.exit := by
  cases b <;> decide

private theorem clause_site_eq_bypassSource (j : Fin 3) : ThreeOr.site j = bypassSource j := by
  revert j; decide

private theorem clause_site_ne_exit (j : Fin 3) : ThreeOr.site j ≠ ThreeOr.clauseStation.exit := by
  revert j; decide

private theorem clause_site_enabled_false (j : Fin 3) :
    ThreeOr.clauseStation.enabled (ThreeOr.site j) false = true := by
  revert j; decide

private theorem clause_site_dest_false (j : Fin 3) :
    ThreeOr.clauseStation.dest (ThreeOr.site j) false = bypassTarget j := by
  revert j; decide

private theorem base_vertex_ne_line_exit (F : Formula n) (u : Name F) :
    Base.vertex u ≠
      (Station.line ThreeOr.clauseStation
        (Station.line doubleStation (Station.line Base.varPair Base.varPair n) (relayNames F).length)
        F.length).exit := by
  rw [line_exit, line_exit, line_exit]
  cases u with
  | literal c j =>
    exact atCell_ne_atTail F.length c (ThreeOr.site j) _
  | relay idx =>
    intro eqv
    exact atCell_ne_atTail (relayNames F).length idx 0 _ (atTail_inj F.length eqv)
  | «variable» x b =>
    intro eqv
    exact atCell_ne_atTail n x (Base.pairSite b) _
      (atTail_inj (relayNames F).length (atTail_inj F.length eqv))
  | spare b =>
    intro eqv
    exact varPair_pairSite_ne_exit b
      (atTail_inj n (atTail_inj (relayNames F).length (atTail_inj F.length eqv)))

theorem base_railSlot_src (F : Formula n) (top : Bool) (r : Rail F)
    (ordinary : ∀ c, r ≠ .clause c) :
    Base.vertex (railSlot F top r ordinary).1 = (railEntry F r ordinary).emit := by
  cases r with
  | clause c => exact False.elim (ordinary c rfl)
  | relay j o => rfl
  | «variable» x b => cases b <;> rfl
  | spare b => cases b <;> rfl

theorem base_railSlot_enabled (F : Formula n) (top : Bool) (r : Rail F)
    (ordinary : ∀ c, r ≠ .clause c) :
    (routedBase F).enabled (Base.vertex (railSlot F top r ordinary).1)
      (railSlot F top r ordinary).2 = true := by
  cases r with
  | clause c => exact False.elim (ordinary c rfl)
  | relay j o =>
    change (Station.line ThreeOr.clauseStation
      (Station.line doubleStation (Station.line Base.varPair Base.varPair n) (relayNames F).length)
      F.length).enabled (atTail F.length (atCell (relayNames F).length (relayId F j o) 0)) _ = true
    rw [(line_tail_slots _ _ _ _ _).1, (line_cell_slots _ _ _ _ _ _).1]
    simp [doubleStation]
  | «variable» x b =>
    change (Station.line ThreeOr.clauseStation
      (Station.line doubleStation (Station.line Base.varPair Base.varPair n) (relayNames F).length)
      F.length).enabled
      (atTail F.length (atTail (relayNames F).length (atCell n x (Base.pairSite b)))) _ = true
    rw [(line_tail_slots _ _ _ _ _).1, (line_tail_slots _ _ _ _ _).1, (line_cell_slots _ _ _ _ _ _).1]
    exact varPair_enabled b (!top)
  | spare b =>
    change (Station.line ThreeOr.clauseStation
      (Station.line doubleStation (Station.line Base.varPair Base.varPair n) (relayNames F).length)
      F.length).enabled
      (atTail F.length (atTail (relayNames F).length (atTail n (Base.pairSite b)))) _ = true
    rw [(line_tail_slots _ _ _ _ _).1, (line_tail_slots _ _ _ _ _).1, (line_tail_slots _ _ _ _ _).1]
    exact varPair_enabled b (!top)

theorem base_railSlot_dest (F : Formula n) (top : Bool) (r : Rail F)
    (ordinary : ∀ c, r ≠ .clause c) :
    (routedBase F).dest (Base.vertex (railSlot F top r ordinary).1)
      (railSlot F top r ordinary).2 = (railExit F r ordinary).emit := by
  have hne := base_vertex_ne_line_exit F (railSlot F top r ordinary).1
  change (if Base.vertex (railSlot F top r ordinary).1 = _ then _ else _) = _
  rw [if_neg hne]
  cases r with
  | clause c => exact False.elim (ordinary c rfl)
  | relay j o =>
    change (Station.line ThreeOr.clauseStation
      (Station.line doubleStation (Station.line Base.varPair Base.varPair n) (relayNames F).length)
      F.length).dest (atTail F.length (atCell (relayNames F).length (relayId F j o) 0)) _ = _
    rw [(line_tail_slots _ _ _ _ _).2, (line_cell_slots _ _ _ _ _ _).2]
    have h0 : (0 : Fin 2) ≠ doubleStation.exit := by decide
    rw [if_neg h0]
    rfl
  | «variable» x b =>
    change (Station.line ThreeOr.clauseStation
      (Station.line doubleStation (Station.line Base.varPair Base.varPair n) (relayNames F).length)
      F.length).dest
      (atTail F.length (atTail (relayNames F).length (atCell n x (Base.pairSite b)))) _ = _
    rw [(line_tail_slots _ _ _ _ _).2, (line_tail_slots _ _ _ _ _).2, (line_cell_slots _ _ _ _ _ _).2]
    rw [if_neg (varPair_pairSite_ne_exit b), varPair_dest]
    rfl
  | spare b =>
    change (Station.line ThreeOr.clauseStation
      (Station.line doubleStation (Station.line Base.varPair Base.varPair n) (relayNames F).length)
      F.length).dest
      (atTail F.length (atTail (relayNames F).length (atTail n (Base.pairSite b)))) _ = _
    rw [(line_tail_slots _ _ _ _ _).2, (line_tail_slots _ _ _ _ _).2, (line_tail_slots _ _ _ _ _).2]
    rw [varPair_dest]
    rfl

theorem base_clause_bypass_src (F : Formula n) (c : Fin F.length) (j : Fin 3) :
    Base.vertex (.literal c j) = (RailVertex.clause c (bypassSource j)).emit := by
  simp [Base.vertex, RailVertex.emit, clause_site_eq_bypassSource]

theorem base_clause_bypass_enabled (F : Formula n) (c : Fin F.length) (j : Fin 3) :
    (routedBase F).enabled (Base.vertex (.literal c j)) false = true := by
  change (Station.line ThreeOr.clauseStation _ F.length).enabled
    (atCell F.length c (ThreeOr.site j)) false = true
  rw [(line_cell_slots _ _ _ _ _ _).1]
  exact clause_site_enabled_false j

theorem base_clause_bypass_dest (F : Formula n) (c : Fin F.length) (j : Fin 3) :
    (routedBase F).dest (Base.vertex (.literal c j)) false =
      (RailVertex.clause c (bypassTarget j)).emit := by
  have hne := base_vertex_ne_line_exit F (.literal c j)
  change (if Base.vertex (.literal c j) = _ then _ else _) = _
  rw [if_neg hne]
  change (Station.line ThreeOr.clauseStation _ F.length).dest
    (atCell F.length c (ThreeOr.site j)) false = _
  rw [(line_cell_slots _ _ _ _ _ _).2, if_neg (clause_site_ne_exit j), clause_site_dest_false j]
  rfl

/-! ### Generic `slotChain` indexing -/

theorem slotChain_length (src : Tag V) (xs : List (SlotAttachment V)) (dst : V) :
    (slotChain src xs dst).length = xs.length + 1 := by
  induction xs generalizing src with
  | nil => rfl
  | cons a xs ih => simp [slotChain, ih]

theorem slotChain_getElem (src : Tag V) (xs : List (SlotAttachment V)) (dst : V)
    (k : Fin (xs.length + 1)) :
    (slotChain src xs dst)[k.val]'(by rw [slotChain_length]; exact k.isLt) =
      (if z : k.val = 0 then src else (xs[k.val - 1]'(by have := k.isLt; omega)).exit,
       if live : k.val < xs.length then (xs[k.val]'live).entry else dst) := by
  induction xs generalizing src with
  | nil =>
    have hk : k.val = 0 := by
      have hlt : k.val < 1 := k.isLt
      omega
    simp [slotChain, hk]
  | cons a xs ih =>
    rcases k with ⟨k, hk⟩
    cases k with
    | zero =>
      simp [slotChain]
    | succ m =>
      have hm : m < xs.length + 1 := by simp at hk; omega
      have hsub := ih a.exit ⟨m, hm⟩
      simp only [slotChain, List.getElem_cons_succ] at hsub ⊢
      rw [hsub]
      cases m with
      | zero =>
        simp
      | succ r =>
        simp

/-! ### Linking `routedHits` directly to `formulaPage` blocks and `armName` -/

/-- Underlying `Arm F` carried by an `ArmId F`. -/
def armIdVal {F : Formula n} : ArmId F → Arm F :=
  Sum.elim Subtype.val Subtype.val

theorem armIdVal_armName (F : Formula n) (i : RailIndex F) (top : Bool) (m : SideIndex F i top) :
    armIdVal (armName F i top m) = (((formulaPage F top).block i).get m).val := by
  cases top <;> rfl

theorem routed_polygon_hits_arms (F : Formula n) (i : RailIndex F)
    (ordinary : ∀ c, railAt F i ≠ .clause c) (top : Bool) :
    ((routedHits F (railSlot F top (railAt F i) ordinary)).reverse).map (hitArm F) =
      ((formulaPage F top).block i).map Subtype.val := by
  rw [routedHits_railSlot_arms F top (railAt F i) ordinary, page_block_values F top i]

theorem routed_polygon_hits_eq (F : Formula n) (i : RailIndex F)
    (ordinary : ∀ c, railAt F i ≠ .clause c) (top : Bool) :
    (routedHits F (railSlot F top (railAt F i) ordinary)).reverse =
      ((formulaPage F top).block i).map (fun s => armHit F s.val) := by
  rw [routedHits_railSlot F top (railAt F i) ordinary, ← page_block_values F top i, List.map_map]
  rfl

theorem routed_polygon_hits_length (F : Formula n) (i : RailIndex F)
    (ordinary : ∀ c, railAt F i ≠ .clause c) (top : Bool) :
    (routedHits F (railSlot F top (railAt F i) ordinary)).reverse.length =
      ((formulaPage F top).block i).length := by
  simpa using congrArg List.length (routed_polygon_hits_eq F i ordinary top)

theorem routed_polygon_hit_eq_armHit (F : Formula n) (i : RailIndex F)
    (ordinary : ∀ c, railAt F i ≠ .clause c) (top : Bool) (m : SideIndex F i top) :
    ((routedHits F (railSlot F top (railAt F i) ordinary)).reverse)[m.val]'(by
      rw [routed_polygon_hits_length F i ordinary top]; exact m.isLt) =
      armHit F (armIdVal (armName F i top m)) := by
  have h := congrArg (fun xs => xs[m.val]?) (routed_polygon_hits_eq F i ordinary top)
  dsimp only at h
  have hm1 : m.val < (routedHits F (railSlot F top (railAt F i) ordinary)).reverse.length := by
    rw [routed_polygon_hits_length F i ordinary top]; exact m.isLt
  rw [List.getElem?_eq_getElem hm1, List.getElem?_map, List.getElem?_eq_getElem m.isLt] at h
  have eqv := Option.some.inj h
  rw [armIdVal_armName]
  exact eqv

theorem routed_polygon_hit_arm (F : Formula n) (i : RailIndex F)
    (ordinary : ∀ c, railAt F i ≠ .clause c) (top : Bool) (m : SideIndex F i top) :
    hitArm F (((routedHits F (railSlot F top (railAt F i) ordinary)).reverse)[m.val]'(by
      rw [routed_polygon_hits_length F i ordinary top]; exact m.isLt)) =
      armIdVal (armName F i top m) := by
  rw [routed_polygon_hit_eq_armHit F i ordinary top m, hitArm_armHit]

/-! ### Segment-by-segment bridge with `PlesnikPolygonChains.polygon_slot_chain` -/

/-- The `k`-th directed segment source in `(routedGraph F).graph` along side `top` of
ordinary rail `i`, mirroring `PlesnikPolygonChains.segmentSource`. -/
def routedRailSegmentSource (F : Formula n) (i : RailIndex F)
    (ordinary : ∀ c, railAt F i ≠ .clause c) (top : Bool)
    (k : Fin (((formulaPage F top).block i).length + 1)) : Tag (routedGraph F).Vertex :=
  if z : k.val = 0 then
    ((routedGraph F).original (railEntry F (railAt F i) ordinary).emit,
     (railSlot F top (railAt F i) ordinary).2)
  else
    (routedHitAttachment F (armHit F (armIdVal (armName F i top ⟨k.val - 1, by have := k.isLt; omega⟩)))).exit

/-- The `k`-th directed segment target in `(routedGraph F).graph` along side `top` of
ordinary rail `i`, mirroring `PlesnikPolygonChains.segmentTarget`. -/
def routedRailSegmentTarget (F : Formula n) (i : RailIndex F)
    (ordinary : ∀ c, railAt F i ≠ .clause c) (top : Bool)
    (k : Fin (((formulaPage F top).block i).length + 1)) : (routedGraph F).Vertex :=
  if live : k.val < ((formulaPage F top).block i).length then
    (routedHitAttachment F (armHit F (armIdVal (armName F i top ⟨k.val, live⟩)))).entry
  else
    (routedGraph F).original (railExit F (railAt F i) ordinary).emit

theorem routedRailSegment_mem_slotChain (F : Formula n) (i : RailIndex F)
    (ordinary : ∀ c, railAt F i ≠ .clause c) (top : Bool)
    (k : Fin (((formulaPage F top).block i).length + 1)) :
    let t := railSlot F top (railAt F i) ordinary
    (routedRailSegmentSource F i ordinary top k, routedRailSegmentTarget F i ordinary top k) ∈
      slotChain ((routedGraph F).original (Base.vertex t.1), t.2)
        (routedSlotAttachments F t).reverse
        ((routedGraph F).original ((routedBase F).dest (Base.vertex t.1) t.2)) := by
  dsimp only
  let t := railSlot F top (railAt F i) ordinary
  have hlen : (routedSlotAttachments F t).reverse.length = ((formulaPage F top).block i).length := by
    rw [routedSlotAttachments_eq, List.length_reverse, List.length_map, ← List.length_reverse]
    exact routed_polygon_hits_length F i ordinary top
  let k' : Fin ((routedSlotAttachments F t).reverse.length + 1) :=
    ⟨k.val, by rw [hlen]; exact k.isLt⟩
  have hmem :
      (slotChain ((routedGraph F).original (Base.vertex t.1), t.2)
        (routedSlotAttachments F t).reverse
        ((routedGraph F).original ((routedBase F).dest (Base.vertex t.1) t.2)))[k'.val]'(by
          rw [slotChain_length]; exact k'.isLt) ∈
      slotChain ((routedGraph F).original (Base.vertex t.1), t.2)
        (routedSlotAttachments F t).reverse
        ((routedGraph F).original ((routedBase F).dest (Base.vertex t.1) t.2)) :=
    List.getElem_mem _
  rw [slotChain_getElem] at hmem
  have hEq :
      (if z : k'.val = 0 then ((routedGraph F).original (Base.vertex t.1), t.2)
       else ((routedSlotAttachments F t).reverse[k'.val - 1]'(by have := k'.isLt; omega)).exit,
       if live : k'.val < (routedSlotAttachments F t).reverse.length then
         ((routedSlotAttachments F t).reverse[k'.val]'live).entry
       else (routedGraph F).original ((routedBase F).dest (Base.vertex t.1) t.2)) =
      (routedRailSegmentSource F i ordinary top k, routedRailSegmentTarget F i ordinary top k) := by
    apply Prod.ext
    · unfold routedRailSegmentSource
      by_cases hz : k.val = 0
      · simp only [k', hz, ↓reduceDIte]
        rw [base_railSlot_src F top (railAt F i) ordinary]
      · simp only [k', hz, ↓reduceDIte]
        have hm : k.val - 1 < ((formulaPage F top).block i).length := by have := k.isLt; omega
        have hmHits : k.val - 1 < (routedHits F t).reverse.length := by
          rw [routed_polygon_hits_length F i ordinary top]; exact hm
        have hAtt :
            (routedSlotAttachments F t).reverse[k.val - 1]'(by rw [hlen]; exact hm) =
              routedHitAttachment F ((routedHits F t).reverse[k.val - 1]'hmHits) := by
          simp only [routedSlotAttachments_eq, ← List.map_reverse, List.getElem_map]
        rw [hAtt, routed_polygon_hit_eq_armHit F i ordinary top ⟨k.val - 1, hm⟩]
    · unfold routedRailSegmentTarget
      by_cases hlive : k.val < ((formulaPage F top).block i).length
      · have hlive' : k'.val < (routedSlotAttachments F t).reverse.length := by
          simpa [k', hlen] using hlive
        simp only [k', hlive, hlive', ↓reduceDIte]
        have hmHits : k.val < (routedHits F t).reverse.length := by
          rw [routed_polygon_hits_length F i ordinary top]; exact hlive
        have hAtt :
            (routedSlotAttachments F t).reverse[k.val]'hlive' =
              routedHitAttachment F ((routedHits F t).reverse[k.val]'hmHits) := by
          simp only [routedSlotAttachments_eq, ← List.map_reverse, List.getElem_map]
        rw [hAtt, routed_polygon_hit_eq_armHit F i ordinary top ⟨k.val, hlive⟩]
      · have hlive' : ¬ k'.val < (routedSlotAttachments F t).reverse.length := by
          simpa [k', hlen] using hlive
        simp only [k', hlive, hlive', ↓reduceDIte]
        rw [base_railSlot_dest F top (railAt F i) ordinary]
  rwa [hEq] at hmem

/-- Unconditional direct bridge between `PlesnikProgramChains.program_slot_chain` (on `routedGraph F`)
and `PlesnikPolygonChains.polygon_slot_chain` (on `surface s`) for every ordinary rail `i`,
every side `top`, and every segment index `k` along the rail (covering upper/lower, even/odd relay
including `lastCol`, unused & repeated literal, and spare families with zero extra hypotheses). -/
theorem routed_polygon_slot_bridge (F : Formula n) (s : SpokeData F) (i : RailIndex F)
    (ordinary : ∀ c, railAt F i ≠ .clause c) (top : Bool)
    (k : Fin (((formulaPage F top).block i).length + 1))
    (w := polygonPlacement F i ordinary) :
    (routedGraph F).graph.enabled
      (routedRailSegmentSource F i ordinary top k).1
      (routedRailSegmentSource F i ordinary top k).2 = true ∧
    (routedGraph F).graph.dest
      (routedRailSegmentSource F i ordinary top k).1
      (routedRailSegmentSource F i ordinary top k).2 =
      routedRailSegmentTarget F i ordinary top k ∧
    (surface s).mate (.inl (segmentSource s i w top k)) =
      .inl (segmentTarget s i w top k) := by
  have hseg := routed_slot_chain_adj F (railSlot F top (railAt F i) ordinary)
    (base_railSlot_enabled F top (railAt F i) ordinary) _
    (routedRailSegment_mem_slotChain F i ordinary top k)
  exact ⟨hseg.1, hseg.2, polygon_slot_chain s i ordinary top k w⟩

/-! ### Direct bridge for clause bypasses (`Rail.clause c`) -/

/-- Unconditional direct bridge between `routedGraph F` and `PlesnikPlacedStations.actual_clause_bypass`
for every clause `c : Fin F.length` and every literal position `j : Fin 3`:
- `(.literal c j, false)` has the unique hit `h := armHit F (.slab (firstCol F) (c, j) false)`,
  splitting the bypass edge `bypassSource j → bypassTarget j` into two enabled arcs
  entering `h`'s gadget at `entryVertex` and leaving at `exitSlot`;
- `(.literal c j, true)` has no hits;
- the unique hit's arm equals the exact `actual_clause_bypass` arm whose contracted stubs mate
  onto `clauseCell (bypassSource j)` and `clauseCell (bypassTarget j)`. -/
theorem routed_clause_bypass_bridge (F : Formula n) (s : SpokeData F)
    (c : Fin F.length) (j : Fin 3) :
    let i := railIndex F (.clause c)
    let w := clausePlacement F i (railAt_index F (.clause c))
    let h := armHit F (.slab (firstCol F) (c, j) false)
    let att := routedHitAttachment F h
    routedHits F (.literal c j, false) = [h] ∧
    routedHits F (.literal c j, true) = [] ∧
    (routedGraph F).graph.enabled
      ((routedGraph F).original (RailVertex.clause c (bypassSource j)).emit) false = true ∧
    (routedGraph F).graph.dest
      ((routedGraph F).original (RailVertex.clause c (bypassSource j)).emit) false = att.entry ∧
    (routedGraph F).graph.enabled att.exit.1 att.exit.2 = true ∧
    (routedGraph F).graph.dest att.exit.1 att.exit.2 =
      (routedGraph F).original (RailVertex.clause c (bypassTarget j)).emit ∧
    ∃ a : SiteOn F true, a.val = hitArm F h ∧
      (surface s).mate (.inl (s.spokes.last (.inl a))) ∈
        ((clauseCell (bypassSource j)).map (clauseReal i w)).map Sum.inl ∧
      (surface s).mate (.inl (s.spokes.first (.inl a))) ∈
        ((clauseCell (bypassTarget j)).map (clauseReal i w)).map Sum.inl := by
  dsimp only
  let h := armHit F (.slab (firstCol F) (c, j) false)
  let att := routedHitAttachment F h
  have hBypass : routedHits F (.literal c j, false) = [h] := routedHits_clause_bypass F c j
  have hInner : routedHits F (.literal c j, true) = [] := routedHits_clause_inner F c j
  have hChain := routed_slot_chain_adj F (.literal c j, false) (base_clause_bypass_enabled F c j)
  have hAtts : (routedSlotAttachments F (.literal c j, false)).reverse = [att] := by
    rw [routedSlotAttachments_eq, hBypass]
    rfl
  rw [hAtts, base_clause_bypass_dest F c j, base_clause_bypass_src F c j] at hChain
  have hSeg0 := hChain
    (((routedGraph F).original (RailVertex.clause c (bypassSource j)).emit, false), att.entry)
    (by simp [slotChain])
  have hSeg1 := hChain
    (att.exit, (routedGraph F).original (RailVertex.clause c (bypassTarget j)).emit)
    (by simp [slotChain])
  obtain ⟨a, haVal, hmSrc, hmDst⟩ := actual_clause_bypass F s c j
  refine ⟨hBypass, hInner, hSeg0.1, hSeg0.2, hSeg1.1, hSeg1.2,
    a, haVal.trans (hitArm_armHit F (.slab (firstCol F) (c, j) false)).symm, hmSrc, hmDst⟩

/-! ### Direct link with `PlesnikHubBijection` bound hub ports (`hubBindOrder` / `hubRing`) -/

theorem scheduledAtOp_eq_scheduledAt (F : Formula n) (k : RoutedOpIndex F) :
    scheduledAtOp F k = scheduledAt F k := rfl

theorem routedTemplateArms_eq_templateArms {F : Formula n} (s : ScheduledHub F) :
    routedTemplateArms s = templateArms s := rfl

private theorem flatMap_pair_length {α β : Type} (f g : α → β) (xs : List α) :
    (xs.flatMap (fun a => [f a, g a])).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem flatMap_pair_even {α β : Type} (f g : α → β) (xs : List α) (i : Nat)
    (hi : i < xs.length) :
    (xs.flatMap (fun a => [f a, g a]))[2 * i]'(by rw [flatMap_pair_length]; omega) =
      f (xs[i]'hi) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ m =>
      have hm : m < xs.length := Nat.lt_of_succ_lt_succ hi
      have hsub := ih m hm
      have heq : 2 * (m + 1) = (2 * m) + 2 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, heq,
        List.getElem_cons_succ, hsub]

private theorem flatMap_pair_odd {α β : Type} (f g : α → β) (xs : List α) (i : Nat)
    (hi : i < xs.length) :
    (xs.flatMap (fun a => [f a, g a]))[2 * i + 1]'(by rw [flatMap_pair_length]; omega) =
      g (xs[i]'hi) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ m =>
      have hm : m < xs.length := Nat.lt_of_succ_lt_succ hi
      have hsub := ih m hm
      have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, heq,
        List.getElem_cons_succ, hsub]

theorem hit_bound_hubRing_length (F : Formula n) (p : Spokes (RealDart F) (ArmId F))
    (h : SlotHit (routedProgram F)) :
    (hubBindOrder (opToHub F h.index) (hubRing F p (opToHub F h.index))).length =
      2 * (slotCount ((routedProgram F).get h.index) + 1) := by
  rw [hubBindOrder_hubRing_eq_slots F p (opToHub F h.index), hubToOp_opToHub F h.index,
    flatMap_pair_length, ← routedTemplateArms_eq_templateArms, ← scheduledAtOp_eq_scheduledAt,
    routedTemplateArms_length (scheduledAtOp_mem F h.index), scheduledAtOp_op F h.index]

/-- For every program hit `h : SlotHit (routedProgram F)`, its template ports `2 * h.port`
(`srcStub h.port`) and `2 * h.port + 1` (`dstStub h.port`) in the bound hub port ring
`hubBindOrder (opToHub F h.index) (hubRing F p (opToHub F h.index))` are precisely
`slotSourceDart p (hitArm F h)` and `slotDestDart p (hitArm F h)`. -/
theorem hit_bound_hubRing_ports (F : Formula n) (p : Spokes (RealDart F) (ArmId F))
    (h : SlotHit (routedProgram F)) :
    let g := opToHub F h.index
    let ring := hubBindOrder g (hubRing F p g)
    ring[2 * h.port.val]'(by rw [hit_bound_hubRing_length]; have := h.port.isLt; omega) =
      slotSourceDart p (hitArm F h) ∧
    ring[2 * h.port.val + 1]'(by rw [hit_bound_hubRing_length]; have := h.port.isLt; omega) =
      slotDestDart p (hitArm F h) := by
  dsimp only
  have hring :
      hubBindOrder (opToHub F h.index) (hubRing F p (opToHub F h.index)) =
        (routedTemplateArms (scheduledAtOp F h.index)).flatMap
          (fun a => [slotSourceDart p a, slotDestDart p a]) := by
    rw [hubBindOrder_hubRing_eq_slots F p (opToHub F h.index), hubToOp_opToHub F h.index]
    rfl
  have hp : h.port.val < (routedTemplateArms (scheduledAtOp F h.index)).length := by
    rw [routedTemplateArms_length (scheduledAtOp_mem F h.index), scheduledAtOp_op F h.index]
    exact h.port.isLt
  have h1 := flatMap_pair_even (slotSourceDart p) (slotDestDart p)
    (routedTemplateArms (scheduledAtOp F h.index)) h.port.val hp
  have h2 := flatMap_pair_odd (slotSourceDart p) (slotDestDart p)
    (routedTemplateArms (scheduledAtOp F h.index)) h.port.val hp
  refine ⟨?_, ?_⟩
  · simp only [hring]; exact h1
  · simp only [hring]; exact h2

private theorem armId_armIdVal_armName (F : Formula n) (i : RailIndex F) (top : Bool)
    (m : SideIndex F i top) :
    armId (armIdVal (armName F i top m)) = armName F i top m := by
  exact armId_armVal (armName F i top m)

private theorem armIdVal_armName_top (F : Formula n) (i : RailIndex F) (top : Bool)
    (m : SideIndex F i top) :
    (armIdVal (armName F i top m)).top = top := by
  cases top with
  | true => exact (arm_on_page _ true).mp (((formulaPage F true).block i).get m).property
  | false => exact (arm_on_page _ false).mp (((formulaPage F false).block i).get m).property

/-- Interior segment endpoints of `PlesnikPolygonChains.polygon_slot_chain` are literally
the `dstStub` (`2 * h.port + 1`) and `srcStub` (`2 * h.port`) darts of the corresponding
hits in `(routedHits F (railSlot F top (railAt F i) ordinary)).reverse` inside their bound
hub disks `hubBindOrder (opToHub F h.index) (hubRing F s.spokes (opToHub F h.index))`. -/
theorem polygon_segment_hub_ports (F : Formula n) (s : SpokeData F) (i : RailIndex F)
    (ordinary : ∀ c, railAt F i ≠ .clause c) (top : Bool)
    (k : Fin (((formulaPage F top).block i).length + 1))
    (w := polygonPlacement F i ordinary) :
    let t := railSlot F top (railAt F i) ordinary
    let hits := (routedHits F t).reverse
    (∀ nz : k.val ≠ 0,
      let h := hits[k.val - 1]'(by rw [routed_polygon_hits_length F i ordinary top]; have := k.isLt; omega)
      segmentSource s i w top k =
        (hubBindOrder (opToHub F h.index) (hubRing F s.spokes (opToHub F h.index)))[2 * h.port.val + 1]'(by
          rw [hit_bound_hubRing_length]; have := h.port.isLt; omega)) ∧
    (∀ live : k.val < ((formulaPage F top).block i).length,
      let h := hits[k.val]'(by rw [routed_polygon_hits_length F i ordinary top]; exact live)
      segmentTarget s i w top k =
        (hubBindOrder (opToHub F h.index) (hubRing F s.spokes (opToHub F h.index)))[2 * h.port.val]'(by
          rw [hit_bound_hubRing_length]; have := h.port.isLt; omega)) := by
  dsimp only
  constructor
  · intro nz
    let m : SideIndex F i top := ⟨k.val - 1, by have := k.isLt; omega⟩
    let h := (routedHits F (railSlot F top (railAt F i) ordinary)).reverse[m.val]'(by
      rw [routed_polygon_hits_length F i ordinary top]; exact m.isLt)
    have hPort := (hit_bound_hubRing_ports F s.spokes h).2
    rw [hPort]
    have hArm : hitArm F h = armIdVal (armName F i top m) :=
      routed_polygon_hit_arm F i ordinary top m
    rw [hArm, slotDestDart, armIdVal_armName_top F i top m, armId_armIdVal_armName F i top m]
    simp [segmentSource, nz, m]
  · intro live
    let m : SideIndex F i top := ⟨k.val, live⟩
    let h := (routedHits F (railSlot F top (railAt F i) ordinary)).reverse[m.val]'(by
      rw [routed_polygon_hits_length F i ordinary top]; exact m.isLt)
    have hPort := (hit_bound_hubRing_ports F s.spokes h).1
    rw [hPort]
    have hArm : hitArm F h = armIdVal (armName F i top m) :=
      routed_polygon_hit_arm F i ordinary top m
    rw [hArm, slotSourceDart, armIdVal_armName_top F i top m, armId_armIdVal_armName F i top m]
    simp [segmentTarget, live, m]

/-- For every clause `c` and literal position `j : Fin 3`, the bound hub port indices
`2 * h.port` (`srcStub`) and `2 * h.port + 1` (`dstStub`) of the unique bypass hit
`h := armHit F (.slab (firstCol F) (c, j) false)` mate directly onto the retained
clause cells `bypassSource j` and `bypassTarget j`. -/
theorem routed_clause_bypass_hub_ports (F : Formula n) (s : SpokeData F)
    (c : Fin F.length) (j : Fin 3) :
    let i := railIndex F (.clause c)
    let w := clausePlacement F i (railAt_index F (.clause c))
    let h := armHit F (.slab (firstCol F) (c, j) false)
    let g := opToHub F h.index
    let ring := hubBindOrder g (hubRing F s.spokes g)
    (surface s).mate (.inl (ring[2 * h.port.val]'(by
        rw [hit_bound_hubRing_length]; have := h.port.isLt; omega))) ∈
      ((clauseCell (bypassSource j)).map (clauseReal i w)).map Sum.inl ∧
    (surface s).mate (.inl (ring[2 * h.port.val + 1]'(by
        rw [hit_bound_hubRing_length]; have := h.port.isLt; omega))) ∈
      ((clauseCell (bypassTarget j)).map (clauseReal i w)).map Sum.inl := by
  dsimp only
  let h := armHit F (.slab (firstCol F) (c, j) false)
  obtain ⟨hSrc, hDst⟩ := hit_bound_hubRing_ports F s.spokes h
  rw [hSrc, hDst, hitArm_armHit]
  have htop : (Arm.slab (firstCol F) (c, j) false).top = true := by
    simp [Arm.top, firstCol]
  rw [slotSourceDart, slotDestDart, if_pos htop, if_pos htop]
  obtain ⟨a, haVal, hmSrc, hmDst⟩ := actual_clause_bypass F s c j
  have hArmId : armId (.slab (firstCol F) (c, j) false) = .inl a := by
    rw [← haVal]
    exact armId_armVal (.inl a)
  rw [hArmId]
  exact ⟨hmSrc, hmDst⟩

end DiceReduction.Plesnik.Layout
