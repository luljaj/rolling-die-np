import DiceReduction.PlesnikProgramChains
import DiceReduction.PlesnikHubOrder
import DiceReduction.PlesnikFanOrder

namespace DiceReduction.Plesnik.Layout
open SlotGraph PortGraphs

attribute [local irreducible] routedProgram

/-!
# Routed Program Separation, Hit-Arm Bijection, and Exact `slotHits` Classification

This module specializes `DiceReduction.Plesnik.PortGraphs` (`PlesnikProgramChains`)
unconditionally to `routedGraph F` and `routedProgram F`:

1. Proves `PortGraphs.Separated` for every operation in `routedProgram F` and
   for every mapped operation `op.map Base.vertex`, unconditionally for every `F`.
2. Specializes `stepPortMap`, `slotHits`, `slotAttachments`, `program_slot_chain`,
   `program_slot_chain_adj`, `program_slot_dest`, `stepPortMap_dstStub`, and
   `stepPortMap_exit_dest` to `routedGraph F` with no separation hypotheses.
3. Establishes a computable bijection `hitArm F` / `armHit F` between all
   `SlotHit (routedProgram F)` and all `Arm F`, matching each hit's `ScheduledHub`
   and exact template port index (`patchSlots` / `templateArms` / `numericTags`).
4. Classifies `routedHits F t` in exact order for every `t : Tag (Name F)`,
   including upper/lower sides, even/odd relays (including `lastCol`), unused and
   repeated literals (via `fan_slot_order`), clause bypasses and inner clause edges,
   and spare stations.
-/

/-! ### Helper lemmas on `relayId`, `prior`, and `slabPackets` -/

theorem relayId_injective (F : Formula n) {j₁ j₂ : Fin (columns F)} {o₁ o₂ : Occurrence F}
    (h : relayId F j₁ o₁ = relayId F j₂ o₂) : j₁ = j₂ ∧ o₁ = o₂ := by
  have e1 := relay_lookup F j₁ o₁
  have e2 := relay_lookup F j₂ o₂
  rw [h] at e1
  have eqv := e1.symm.trans e2
  exact ⟨congrArg Prod.fst eqv, congrArg Prod.snd eqv⟩

theorem prior_injective (F : Formula n) (j : Fin (columns F)) {a b : Occurrence F}
    (h : prior F j a = prior F j b) : a = b := by
  unfold prior at h
  split at h
  · exact Prod.ext (Base.Branch.literal.inj h).1 (Base.Branch.literal.inj h).2
  · exact (relayId_injective F (Base.Branch.relay.inj h)).2

theorem orderAt_nodup (F : Formula n) (k : Nat) : (orderAt F k).Nodup :=
  (route_perm ((schedule F).take k) (occurrences F)).symm.nodup (occ_unique F)

theorem slabPackets_pair_ne (F : Formula n) (j : Nat) {a b : Occurrence F}
    (h : Packet.pair a b ∈ slabPackets F j) : a ≠ b := by
  obtain ⟨pre, post, eq⟩ := List.append_of_mem h
  have hnd : ((slabPackets F j).flatMap Packet.west).Nodup := by
    rw [(slab_banks F j).1]
    exact orderAt_nodup F j
  rw [eq, List.flatMap_append, List.flatMap_cons] at hnd
  have tailNd := (List.pairwise_append.mp hnd).2.1
  have midNd := (List.pairwise_append.mp tailNd).1
  simp only [Packet.west] at midNd
  exact (List.pairwise_cons.mp midNd).1 b (List.mem_singleton.mpr rfl)

/-! ### Unconditional `Separated` for `routedProgram F` and mapped routed ops -/

theorem slab_packet_separated (F : Formula n) (j : Fin (columns F)) {p : Packet (Occurrence F)}
    (hp : p ∈ slabPackets F j.val) :
    Separated (p.op (j.val % 2 == 0) (spanLink F j)) := by
  cases p with
  | one o =>
    intro a b eqv
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    apply Fin.ext
    change a < 2 at ha
    change b < 2 at hb
    match a, b with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 | 1, 0 =>
      simp [patchSlots, twoSlots, Packet.op, spanLink] at eqv
    | _ + 2, _ | _, _ + 2 => omega
  | pair u v =>
    have huv : u ≠ v := slabPackets_pair_ne F j.val hp
    have hprior : prior F j u ≠ prior F j v := fun eq => huv (prior_injective F j eq)
    have hrel : relayId F j u ≠ relayId F j v := fun eq => huv (relayId_injective F eq).2
    intro a b eqv
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    apply Fin.ext
    change a < 4 at ha
    change b < 4 at hb
    cases hflip : (j.val % 2 == 0)
    all_goals
      rw [hflip] at eqv
      match a, b with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
      | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 0, 3 | 3, 0
      | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 2, 3 | 3, 2 =>
        simp [patchSlots, fourSlots, Packet.op, spanLink, Prod.swap,
          hprior, hprior.symm, hrel, hrel.symm] at eqv
      | _ + 4, _ | _, _ + 4 => omega

theorem scheduled_separated {F : Formula n} {s : ScheduledHub F} (hs : s ∈ hubProgram F) :
    Separated s.op := by
  simp only [hubProgram, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton,
    bySlab] at hs
  rcases hs with ((⟨j, _, p, hp, rfl⟩ | ⟨o, _, rfl⟩) | ⟨x, _, rfl⟩) | rfl
  · exact slab_packet_separated F j hp
  · intro a b eqv
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    apply Fin.ext; change a < 2 at ha; change b < 2 at hb
    match a, b with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 | 1, 0 => simp [fanHub, patchSlots, twoSlots, fanLink] at eqv
    | _ + 2, _ | _, _ + 2 => omega
  · intro a b eqv
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    apply Fin.ext; change a < 2 at ha; change b < 2 at hb
    match a, b with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 | 1, 0 => simp [varHub, patchSlots, twoSlots, Base.variableLink] at eqv
    | _ + 2, _ | _, _ + 2 => omega
  · intro a b eqv
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    apply Fin.ext; change a < 2 at ha; change b < 2 at hb
    match a, b with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 | 1, 0 => simp [spareHub, patchSlots, twoSlots, Base.spareLink] at eqv
    | _ + 2, _ | _, _ + 2 => omega

/-- Unconditional separation of every operation in `routedProgram F`. -/
theorem routedProgram_separated (F : Formula n) :
    ∀ op ∈ routedProgram F, Separated op := by
  intro op hop
  rw [← hub_program_ops F] at hop
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hop
  exact scheduled_separated hs

/-- Unconditional separation of every mapped operation `op.map Base.vertex`
in `routedGraph F`. -/
theorem routedProgram_mapped_separated (F : Formula n) :
    ∀ op ∈ routedProgram F, Separated (op.map Base.vertex) :=
  fun op hop => separated_map Base.vertex (@Base.vertex_inj _ _ _) op (routedProgram_separated F op hop)

/-! ### Unconditional specialization of `PlesnikProgramChains` to `routedGraph F` -/

abbrev routedBase (F : Formula n) :=
  Base.base F.length (relayNames F).length n

abbrev RoutedOpIndex (F : Formula n) := Fin (routedProgram F).length

def routedStepPortMap (F : Formula n) (k : RoutedOpIndex F) :
    PortMap (templateExpansion ((routedProgram F).get k)).Vertex (routedGraph F).Vertex :=
  stepPortMap (routedBase F) Base.vertex (routedProgram F) (routedProgram_mapped_separated F) k

theorem routedStepPortMap_agrees (F : Formula n) (k : RoutedOpIndex F) :
    (routedStepPortMap F k).Agrees
      (templateExpansion ((routedProgram F).get k)).graph (routedGraph F).graph :=
  stepPortMap_agrees (routedBase F) Base.vertex (routedProgram F) (routedProgram_mapped_separated F) k

theorem routedStepPortMap_internal (F : Formula n) (k : RoutedOpIndex F)
    {x : (templateExpansion ((routedProgram F).get k)).Vertex}
    (hi : IsInternal ((routedProgram F).get k) x) (s : Bool) :
    (routedStepPortMap F k).valid (x, s) ∧
    (routedStepPortMap F k).trusted (x, s) ∧
    (routedStepPortMap F k).bit x s = s ∧
    (∀ u : Base.Vertex F.length (relayNames F).length n,
      (routedStepPortMap F k).point x ≠ (routedGraph F).original u) :=
  stepPortMap_internal (routedBase F) Base.vertex (routedProgram F)
    (routedProgram_mapped_separated F) k hi s

theorem routedStepPortMap_internal_dest (F : Formula n) (k : RoutedOpIndex F)
    {x : (templateExpansion ((routedProgram F).get k)).Vertex}
    (hi : IsInternal ((routedProgram F).get k) x) (s : Bool) :
    (routedGraph F).graph.dest ((routedStepPortMap F k).point x) s =
      (routedStepPortMap F k).point ((templateExpansion ((routedProgram F).get k)).graph.dest x s) :=
  stepPortMap_internal_dest (routedBase F) Base.vertex (routedProgram F)
    (routedProgram_mapped_separated F) k hi s

theorem routedStepPortMap_internal_enabled (F : Formula n) (k : RoutedOpIndex F)
    {x : (templateExpansion ((routedProgram F).get k)).Vertex}
    (hi : IsInternal ((routedProgram F).get k) x) (s : Bool) :
    (routedGraph F).graph.enabled ((routedStepPortMap F k).point x) s =
      (templateExpansion ((routedProgram F).get k)).graph.enabled x s :=
  stepPortMap_internal_enabled (routedBase F) Base.vertex (routedProgram F)
    (routedProgram_mapped_separated F) k hi s

theorem routedStepPortMap_internal_inj (F : Formula n) (k₁ k₂ : RoutedOpIndex F)
    {x₁ : (templateExpansion ((routedProgram F).get k₁)).Vertex}
    {x₂ : (templateExpansion ((routedProgram F).get k₂)).Vertex}
    (h₁ : IsInternal ((routedProgram F).get k₁) x₁)
    (h₂ : IsInternal ((routedProgram F).get k₂) x₂)
    (eqv : (routedStepPortMap F k₁).point x₁ = (routedStepPortMap F k₂).point x₂) :
    ∃ h : k₁ = k₂, h ▸ x₁ = x₂ :=
  stepPortMap_internal_inj (routedBase F) Base.vertex (routedProgram F)
    (routedProgram_mapped_separated F) k₁ k₂ h₁ h₂ eqv

theorem routedGraph_vertex_cases (F : Formula n) (y : (routedGraph F).Vertex) :
    (∃ u : Base.Vertex F.length (relayNames F).length n, y = (routedGraph F).original u) ∨
    (∃ (k : RoutedOpIndex F) (x : (templateExpansion ((routedProgram F).get k)).Vertex),
      IsInternal ((routedProgram F).get k) x ∧ y = (routedStepPortMap F k).point x) :=
  program_vertex_cases (routedBase F) Base.vertex (routedProgram F)
    (routedProgram_mapped_separated F) y

/-- All program hits of a named slot `t : Tag (Name F)` in `routedGraph F`, in
installation order. -/
def routedHits (F : Formula n) (t : Tag (Name F)) : List (SlotHit (routedProgram F)) :=
  slotHits Base.vertex (routedProgram F) (Base.vertex t.1, t.2)

theorem routedHits_eq_id (F : Formula n) (t : Tag (Name F)) :
    routedHits F t = slotHits id (routedProgram F) t :=
  slotHits_comp id Base.vertex (@Base.vertex_inj _ _ _) (routedProgram F) t

theorem routedHits_mem_iff (F : Formula n) (t : Tag (Name F)) (h : SlotHit (routedProgram F)) :
    h ∈ routedHits F t ↔ patchSlots ((routedProgram F).get h.index) h.port = t := by
  rw [routedHits_eq_id]
  exact slotHits_mem_iff id (routedProgram F) (fun op hop => by
    simpa [Patch.map] using separated_map id (fun e => e) op (routedProgram_separated F op hop)) t h

/-- Any base vertex outside the image of `Base.vertex` receives no hits at all. -/
theorem slotHits_non_branch (F : Formula n)
    (t : Tag (Base.Vertex F.length (relayNames F).length n))
    (nonBranch : ∀ u : Name F, t.1 ≠ Base.vertex u) :
    slotHits Base.vertex (routedProgram F) t = [] := by
  rw [slotHits_eq_filterMap]
  apply List.filterMap_eq_nil_iff.mpr
  intro k _
  have hnone : findMappedPort Base.vertex ((routedProgram F).get k) t = none := by
    apply List.find?_eq_none.mpr
    intro i _
    simp only [decide_eq_true_eq]
    intro eqv
    exact nonBranch (patchSlots ((routedProgram F).get k) i).1 (congrArg Prod.fst eqv).symm
  rw [hnone]
  rfl

def routedHitAttachment (F : Formula n) (h : SlotHit (routedProgram F)) :
    SlotAttachment (routedGraph F).Vertex :=
  hitAttachment (routedBase F) Base.vertex (routedProgram F) (routedProgram_mapped_separated F) h

def routedSlotAttachments (F : Formula n) (t : Tag (Name F)) :
    List (SlotAttachment (routedGraph F).Vertex) :=
  slotAttachments (routedBase F) Base.vertex (routedProgram F)
    (routedProgram_mapped_separated F) (Base.vertex t.1, t.2)

theorem routedSlotAttachments_eq (F : Formula n) (t : Tag (Name F)) :
    routedSlotAttachments F t = (routedHits F t).map (routedHitAttachment F) := rfl

theorem routed_slot_chain (F : Formula n) (t : Tag (Name F)) :
    ∀ seg ∈ slotChain ((routedGraph F).original (Base.vertex t.1), t.2)
        (routedSlotAttachments F t).reverse
        ((routedGraph F).original ((routedBase F).dest (Base.vertex t.1) t.2)),
      (routedGraph F).graph.dest seg.1.1 seg.1.2 = seg.2 :=
  program_slot_chain (routedBase F) Base.vertex (routedProgram F)
    (routedProgram_mapped_separated F) (Base.vertex t.1, t.2)

theorem routed_slot_chain_adj (F : Formula n) (t : Tag (Name F))
    (live : (routedBase F).enabled (Base.vertex t.1) t.2 = true) :
    ∀ seg ∈ slotChain ((routedGraph F).original (Base.vertex t.1), t.2)
        (routedSlotAttachments F t).reverse
        ((routedGraph F).original ((routedBase F).dest (Base.vertex t.1) t.2)),
      (routedGraph F).graph.enabled seg.1.1 seg.1.2 = true ∧
      (routedGraph F).graph.dest seg.1.1 seg.1.2 = seg.2 :=
  program_slot_chain_adj (routedBase F) Base.vertex (routedProgram F)
    (routedProgram_mapped_separated F) (Base.vertex t.1, t.2) live

theorem routed_slot_dest (F : Formula n) (t : Tag (Name F)) :
    (routedGraph F).graph.dest ((routedGraph F).original (Base.vertex t.1)) t.2 =
      slotChainTarget (routedSlotAttachments F t).reverse
        ((routedGraph F).original ((routedBase F).dest (Base.vertex t.1) t.2)) :=
  program_slot_dest (routedBase F) Base.vertex (routedProgram F)
    (routedProgram_mapped_separated F) (Base.vertex t.1, t.2)

theorem routed_slot_dest_last (F : Formula n) (t : Tag (Name F)) :
    (routedGraph F).graph.dest ((routedGraph F).original (Base.vertex t.1)) t.2 =
      match (routedHits F t).getLast? with
      | none => (routedGraph F).original ((routedBase F).dest (Base.vertex t.1) t.2)
      | some h =>
        (routedStepPortMap F h.index).point (entryVertex ((routedProgram F).get h.index) h.port) := by
  have h := program_slot_dest_last (routedBase F) Base.vertex (routedProgram F)
    (routedProgram_mapped_separated F) (Base.vertex t.1, t.2)
  dsimp only at h
  cases hlast : (routedHits F t).getLast? with
  | none =>
    change (routedGraph F).graph.dest _ _ = _ at h
    rw [show slotHits Base.vertex (routedProgram F) (Base.vertex t.1, t.2) = routedHits F t from rfl,
      hlast] at h
    exact h
  | some u =>
    change (routedGraph F).graph.dest _ _ = _ at h
    rw [show slotHits Base.vertex (routedProgram F) (Base.vertex t.1, t.2) = routedHits F t from rfl,
      hlast] at h
    exact h

theorem routed_stepPortMap_dstStub (F : Formula n) (k : RoutedOpIndex F)
    (i : Fin (slotCount ((routedProgram F).get k) + 1)) :
    let t := patchSlots ((routedProgram F).get k) i
    let earlier := (routedHits F t).filter (fun h => decide (h.index.val < k.val))
    (routedStepPortMap F k).point ((templateExpansion ((routedProgram F).get k)).original (dstStub i)) =
      match earlier.getLast? with
      | none => (routedGraph F).original ((routedBase F).dest (Base.vertex t.1) t.2)
      | some h =>
        (routedStepPortMap F h.index).point (entryVertex ((routedProgram F).get h.index) h.port) := by
  have h := stepPortMap_dstStub (routedBase F) Base.vertex (routedProgram F)
    (routedProgram_mapped_separated F) k i
  dsimp only [mappedSlot] at h ⊢
  cases hlast : ((routedHits F (patchSlots ((routedProgram F).get k) i)).filter
      (fun u => decide (u.index.val < k.val))).getLast? with
  | none =>
    change (routedStepPortMap F k).point _ = _ at h
    rw [show slotHits Base.vertex (routedProgram F)
        (Base.vertex (patchSlots ((routedProgram F).get k) i).1,
         (patchSlots ((routedProgram F).get k) i).2) =
        routedHits F (patchSlots ((routedProgram F).get k) i) from rfl, hlast] at h
    exact h
  | some u =>
    change (routedStepPortMap F k).point _ = _ at h
    rw [show slotHits Base.vertex (routedProgram F)
        (Base.vertex (patchSlots ((routedProgram F).get k) i).1,
         (patchSlots ((routedProgram F).get k) i).2) =
        routedHits F (patchSlots ((routedProgram F).get k) i) from rfl, hlast] at h
    exact h

theorem routed_stepPortMap_exit_dest (F : Formula n) (k : RoutedOpIndex F)
    (i : Fin (slotCount ((routedProgram F).get k) + 1)) :
    let t := patchSlots ((routedProgram F).get k) i
    let earlier := (routedHits F t).filter (fun h => decide (h.index.val < k.val))
    (routedGraph F).graph.dest
      ((routedStepPortMap F k).point (exitSlot ((routedProgram F).get k) i).1)
      (exitSlot ((routedProgram F).get k) i).2 =
      match earlier.getLast? with
      | none => (routedGraph F).original ((routedBase F).dest (Base.vertex t.1) t.2)
      | some h =>
        (routedStepPortMap F h.index).point (entryVertex ((routedProgram F).get h.index) h.port) := by
  have h := stepPortMap_exit_dest (routedBase F) Base.vertex (routedProgram F)
    (routedProgram_mapped_separated F) k i
  dsimp only [mappedSlot] at h ⊢
  cases hlast : ((routedHits F (patchSlots ((routedProgram F).get k) i)).filter
      (fun u => decide (u.index.val < k.val))).getLast? with
  | none =>
    change (routedGraph F).graph.dest _ _ = _ at h
    rw [show slotHits Base.vertex (routedProgram F)
        (Base.vertex (patchSlots ((routedProgram F).get k) i).1,
         (patchSlots ((routedProgram F).get k) i).2) =
        routedHits F (patchSlots ((routedProgram F).get k) i) from rfl, hlast] at h
    exact h
  | some u =>
    change (routedGraph F).graph.dest _ _ = _ at h
    rw [show slotHits Base.vertex (routedProgram F)
        (Base.vertex (patchSlots ((routedProgram F).get k) i).1,
         (patchSlots ((routedProgram F).get k) i).2) =
        routedHits F (patchSlots ((routedProgram F).get k) i) from rfl, hlast] at h
    exact h

/-! ### `scheduledAt`, `templateArms`, and the computable bijection `hitArm` / `armHit` -/

theorem routed_hubProgram_length (F : Formula n) :
    (hubProgram F).length = (routedProgram F).length := by
  simpa using congrArg List.length (hub_program_ops F)

/-- The `ScheduledHub` at step index `k` of `routedProgram F`. -/
def scheduledAtOp (F : Formula n) (k : RoutedOpIndex F) : ScheduledHub F :=
  (hubProgram F)[k.val]'(by rw [routed_hubProgram_length F]; exact k.isLt)

theorem scheduledAtOp_mem (F : Formula n) (k : RoutedOpIndex F) :
    scheduledAtOp F k ∈ hubProgram F :=
  List.getElem_mem _

theorem scheduledAtOp_op (F : Formula n) (k : RoutedOpIndex F) :
    (scheduledAtOp F k).op = (routedProgram F).get k := by
  have h := congrArg (fun xs => xs[k.val]?) (hub_program_ops F)
  dsimp only at h
  have hk : k.val < (hubProgram F).length := by rw [routed_hubProgram_length F]; exact k.isLt
  rw [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem k.isLt] at h
  exact Option.some.inj h

/-- The arms of a `ScheduledHub` ordered to match the numbered template ports
`0, ..., slotCount s.op` (i.e. `patchSlots s.op` and `PlesnikHubOrder.numericTags s`). -/
def routedTemplateArms {F : Formula n} (s : ScheduledHub F) : List (Arm F) :=
  if s.top then s.arms
  else match s.op with
    | .single _ => s.arms
    | .crossing _ _ => s.arms.drop 1 ++ s.arms.take 1

theorem routedTemplateArms_perm_arms {F : Formula n} (s : ScheduledHub F) :
    (routedTemplateArms s).Perm s.arms := by
  unfold routedTemplateArms
  split
  · exact List.Perm.refl _
  · cases s.op with
    | single _ => exact List.Perm.refl _
    | crossing _ _ =>
      exact List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop 1 s.arms))

theorem routedTemplateArms_tags {F : Formula n} {s : ScheduledHub F} (hs : s ∈ hubProgram F) :
    (routedTemplateArms s).map Arm.tag = (List.finRange (slotCount s.op + 1)).map (patchSlots s.op) := by
  simp only [hubProgram, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton,
    bySlab] at hs
  rcases hs with ((⟨j, _, p, _, rfl⟩ | ⟨o, _, rfl⟩) | ⟨x, _, rfl⟩) | rfl
  · cases p <;> by_cases even : j.val % 2 = 0
    all_goals have parity : (j.val % 2 = 1) ↔ ¬ j.val % 2 = 0 := by omega
    all_goals simp [routedTemplateArms, slabHub, packetArms, Packet.op, Arm.tag,
      slotCount, patchSlots, twoSlots, fourSlots, List.finRange,
      even, parity, beq_eq_false_iff_ne, spanLink, Prod.swap]
  · simp [routedTemplateArms, fanHub, Arm.tag, slotCount, patchSlots, twoSlots, List.finRange]
  · simp [routedTemplateArms, varHub, Base.variableLink, Arm.tag, slotCount, patchSlots, twoSlots, List.finRange]
  · simp [routedTemplateArms, spareHub, Base.spareLink, Arm.tag, slotCount, patchSlots, twoSlots, List.finRange]

theorem routedTemplateArms_length {F : Formula n} {s : ScheduledHub F} (hs : s ∈ hubProgram F) :
    (routedTemplateArms s).length = slotCount s.op + 1 := by
  have h := congrArg List.length (routedTemplateArms_tags hs)
  simpa using h

theorem routedTemplateArms_tag_eq_patchSlots {F : Formula n} {s : ScheduledHub F}
    (hs : s ∈ hubProgram F) (i : Fin (slotCount s.op + 1)) :
    ((routedTemplateArms s)[i.val]'(by rw [routedTemplateArms_length hs]; exact i.isLt)).tag =
      patchSlots s.op i := by
  have h := congrArg (fun xs => xs[i.val]?) (routedTemplateArms_tags hs)
  dsimp only at h
  have hi : i.val < (routedTemplateArms s).length := by rw [routedTemplateArms_length hs]; exact i.isLt
  have hfin : i.val < (List.finRange (slotCount s.op + 1)).length := by simp
  rw [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_map, List.getElem?_eq_getElem hfin] at h
  simpa using Option.some.inj h

/-- Agreement of `routedTemplateArms` with `PlesnikHubOrder.numericTags` and `portTags`. -/
theorem numericTags_eq_routedTemplateArms {F : Formula n} {s : ScheduledHub F}
    (hs : s ∈ hubProgram F) :
    numericTags s = (routedTemplateArms s).flatMap (fun a => [(a.tag, false), (a.tag, true)]) := by
  rw [template_ports hs]
  have htags := routedTemplateArms_tags hs
  have hflat :
      (routedTemplateArms s).flatMap (fun a => [(a.tag, false), (a.tag, true)]) =
        ((routedTemplateArms s).map Arm.tag).flatMap (fun t => [(t, false), (t, true)]) := by
    rw [List.flatMap_map]
  rw [hflat, htags]
  cases s.op with
  | single p => rcases p with ⟨a, b⟩; rfl
  | crossing p q => rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩; rfl

/-- The unique `Arm F` attached at program hit `h : SlotHit (routedProgram F)`. -/
def hitArm (F : Formula n) (h : SlotHit (routedProgram F)) : Arm F :=
  (routedTemplateArms (scheduledAtOp F h.index))[h.port.val]'(by
    rw [routedTemplateArms_length (scheduledAtOp_mem F h.index), scheduledAtOp_op F h.index]
    exact h.port.isLt)

private theorem patchSlots_cast {V : Type} {op₁ op₂ : Patch V} (eq : op₁ = op₂)
    (i : Fin (slotCount op₂ + 1)) :
    patchSlots op₁ (i.cast (by rw [eq])) = patchSlots op₂ i := by
  subst eq; rfl

theorem hitArm_tag (F : Formula n) (h : SlotHit (routedProgram F)) :
    (hitArm F h).tag = patchSlots ((routedProgram F).get h.index) h.port := by
  have h1 := routedTemplateArms_tag_eq_patchSlots (scheduledAtOp_mem F h.index)
    (h.port.cast (by rw [scheduledAtOp_op F h.index]))
  exact h1.trans (patchSlots_cast (scheduledAtOp_op F h.index) h.port)

theorem hitArm_mappedSlot (F : Formula n) (h : SlotHit (routedProgram F)) :
    (Base.vertex (hitArm F h).tag.1, (hitArm F h).tag.2) =
      mappedSlot Base.vertex ((routedProgram F).get h.index) h.port := by
  simp only [mappedSlot, hitArm_tag]

theorem hitArm_mem_templateArms (F : Formula n) (h : SlotHit (routedProgram F)) :
    hitArm F h ∈ routedTemplateArms (scheduledAtOp F h.index) :=
  List.getElem_mem _

theorem hitArm_mem_arms (F : Formula n) (h : SlotHit (routedProgram F)) :
    hitArm F h ∈ (scheduledAtOp F h.index).arms :=
  (routedTemplateArms_perm_arms (scheduledAtOp F h.index)).mem_iff.mp (hitArm_mem_templateArms F h)

theorem hitArm_top (F : Formula n) (h : SlotHit (routedProgram F)) :
    (hitArm F h).top = (scheduledAtOp F h.index).top :=
  (hub_arms (scheduledAtOp_mem F h.index)).2 _ (hitArm_mem_arms F h)

private theorem flatMap_perm_of_pointwise {α β : Type} (f g : α → List β) (xs : List α)
    (h : ∀ x ∈ xs, (f x).Perm (g x)) :
    (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (h x (List.mem_cons_self ..)).append (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem hubProgram_templateArms_perm_pages (F : Formula n) :
    ((hubProgram F).flatMap routedTemplateArms).Perm
      ((railPage F true).word ++ (railPage F false).word) := by
  have p1 : ((hubProgram F).flatMap routedTemplateArms).Perm
      ((hubProgram F).flatMap ScheduledHub.arms) :=
    flatMap_perm_of_pointwise routedTemplateArms ScheduledHub.arms (hubProgram F)
      (fun s _ => routedTemplateArms_perm_arms s)
  have p2 : (((railPage F true).stars ++ (railPage F false).stars).flatMap Prod.snd).Perm
      ((hubProgram F).flatMap ScheduledHub.arms) := by
    have p := (hub_census F).flatMap_right Prod.snd
    simpa [ScheduledHub.info, List.flatMap_map, Function.comp_def] using p
  have p3 : (((railPage F true).stars ++ (railPage F false).stars).flatMap Prod.snd).Perm
      ((railPage F true).word ++ (railPage F false).word) := by
    rw [List.flatMap_append]
    exact (railPage F true).star_sites.append (railPage F false).star_sites
  exact p1.trans (p2.symm.trans p3)

theorem hubProgram_templateArms_nodup (F : Formula n) :
    ((hubProgram F).flatMap routedTemplateArms).Nodup := by
  have hnd : ((railPage F true).word ++ (railPage F false).word).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨rail_page_unique F true, rail_page_unique F false, ?_⟩
    intro a ha b hb eq
    subst eq
    have ht := (arm_on_page a true).mp ha
    have hf := (arm_on_page a false).mp hb
    rw [ht] at hf
    cases hf
  exact (hubProgram_templateArms_perm_pages F).symm.nodup hnd

theorem arm_mem_hubProgram_templateArms (F : Formula n) (a : Arm F) :
    a ∈ (hubProgram F).flatMap routedTemplateArms := by
  rw [(hubProgram_templateArms_perm_pages F).mem_iff]
  cases h : a.top with
  | true => exact List.mem_append_left _ ((arm_on_page a true).mpr h)
  | false => exact List.mem_append_right _ ((arm_on_page a false).mpr h)

/-- Enumeration of all `SlotHit (routedProgram F)` in `(index, port)` order. -/
def allRoutedHits (F : Formula n) : List (SlotHit (routedProgram F)) :=
  (List.finRange (routedProgram F).length).flatMap (fun k =>
    (List.finRange (slotCount ((routedProgram F).get k) + 1)).map (SlotHit.mk k))

theorem allRoutedHits_map_hitArm (F : Formula n) :
    (allRoutedHits F).map (hitArm F) = (hubProgram F).flatMap routedTemplateArms := by
  have hrow (k : RoutedOpIndex F) :
      ((List.finRange (slotCount ((routedProgram F).get k) + 1)).map (SlotHit.mk k)).map (hitArm F) =
        routedTemplateArms (scheduledAtOp F k) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_map, List.length_finRange,
        routedTemplateArms_length (scheduledAtOp_mem F k), scheduledAtOp_op F k]
    · intro i hi₁ hi₂
      simp [hitArm]
  have hfin : (List.finRange (routedProgram F).length).map (scheduledAtOp F) = hubProgram F := by
    apply List.ext_getElem
    · simp [routed_hubProgram_length F]
    · intro i hi₁ hi₂
      simp [scheduledAtOp]
  rw [allRoutedHits, List.map_flatMap, ← hfin, List.flatMap_map]
  exact congrArg List.flatten (List.map_congr_left (fun k _ => hrow k))

theorem allRoutedHits_mem (F : Formula n) (h : SlotHit (routedProgram F)) :
    h ∈ allRoutedHits F :=
  List.mem_flatMap.mpr ⟨h.index, List.mem_ofFn.mpr ⟨h.index, rfl⟩,
    List.mem_map.mpr ⟨h.port, List.mem_ofFn.mpr ⟨h.port, rfl⟩, rfl⟩⟩

theorem allRoutedHits_nodup (F : Formula n) : (allRoutedHits F).Nodup := by
  have hnd : ((allRoutedHits F).map (hitArm F)).Nodup := by
    rw [allRoutedHits_map_hitArm]
    exact hubProgram_templateArms_nodup F
  exact (List.pairwise_map.mp hnd).imp (fun ne eq => ne (congrArg (hitArm F) eq))

theorem hitArm_injective (F : Formula n) {h₁ h₂ : SlotHit (routedProgram F)}
    (eqv : hitArm F h₁ = hitArm F h₂) : h₁ = h₂ := by
  have hnd : ((allRoutedHits F).map (hitArm F)).Nodup := by
    rw [allRoutedHits_map_hitArm]
    exact hubProgram_templateArms_nodup F
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (allRoutedHits_mem F h₁)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (allRoutedHits_mem F h₂)
  by_cases same : i = j
  · subst same; rfl
  · have ord : i < j ∨ j < i := by omega
    have hi' : i < ((allRoutedHits F).map (hitArm F)).length := by simpa using hi
    have hj' : j < ((allRoutedHits F).map (hitArm F)).length := by simpa using hj
    rcases ord with lt | gt
    · exact False.elim (List.pairwise_iff_getElem.mp hnd i j hi' hj' lt (by simpa using eqv))
    · exact False.elim (List.pairwise_iff_getElem.mp hnd j i hj' hi' gt (by simpa using eqv.symm))

private theorem find?_isSome_of_exists {α : Type} {xs : List α} {p : α → Bool}
    (h : ∃ x ∈ xs, p x = true) : (xs.find? p).isSome = true := by
  cases hf : xs.find? p with
  | some _ => rfl
  | none =>
    obtain ⟨x, hx, hpx⟩ := h
    exact False.elim (List.find?_eq_none.mp hf x hx hpx)

/-- Explicit computable inverse of `hitArm F`: returns the unique `SlotHit (routedProgram F)`
whose arm is `a`. -/
def armHit (F : Formula n) (a : Arm F) : SlotHit (routedProgram F) :=
  ((allRoutedHits F).find? (fun h => decide (hitArm F h = a))).get (by
    apply find?_isSome_of_exists
    have hmem : a ∈ (allRoutedHits F).map (hitArm F) := by
      rw [allRoutedHits_map_hitArm]
      exact arm_mem_hubProgram_templateArms F a
    obtain ⟨h, hh, eqv⟩ := List.mem_map.mp hmem
    exact ⟨h, hh, decide_eq_true eqv⟩)

theorem hitArm_armHit (F : Formula n) (a : Arm F) : hitArm F (armHit F a) = a := by
  have hsome :
      (allRoutedHits F).find? (fun h => decide (hitArm F h = a)) = some (armHit F a) :=
    (Option.some_get _).symm
  exact of_decide_eq_true (List.find?_some (p := fun h => decide (hitArm F h = a)) hsome)

theorem armHit_hitArm (F : Formula n) (h : SlotHit (routedProgram F)) :
    armHit F (hitArm F h) = h :=
  hitArm_injective F (hitArm_armHit F (hitArm F h))

theorem armHit_injective (F : Formula n) {a b : Arm F} (h : armHit F a = armHit F b) : a = b := by
  simpa [hitArm_armHit] using congrArg (hitArm F) h

theorem armHit_unique (F : Formula n) (a : Arm F) (h : SlotHit (routedProgram F)) :
    hitArm F h = a ↔ h = armHit F a := by
  constructor
  · intro eqv; rw [← eqv, armHit_hitArm]
  · rintro rfl; exact hitArm_armHit F a

/-! ### Master hit-list identity: `(routedHits F t).map (hitArm F)` -/

private theorem filter_eq_singleton_of_nodup {α : Type} {xs : List α} {p : α → Bool} {a₀ : α}
    (nd : xs.Nodup) (mem : a₀ ∈ xs) (uniq : ∀ a ∈ xs, p a = true ↔ a = a₀) :
    xs.filter p = [a₀] := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem mem
  rw [List.filter_append, List.filter_cons]
  have hpre : pre.filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha hp
    have eq := (uniq a (List.mem_append_left _ ha)).mp hp
    subst eq
    have hpw := (List.pairwise_append.mp nd).2.2
    exact hpw a ha a (List.mem_cons_self ..) rfl
  have hpost : post.filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha hp
    have eq := (uniq a (List.mem_append_right _ (List.mem_cons_of_mem _ ha))).mp hp
    subst eq
    have hnd2 := (List.pairwise_append.mp nd).2.1
    exact (List.nodup_cons.mp hnd2).1 ha
  rw [hpre, hpost, (uniq a₀ (List.mem_append_right _ (List.mem_cons_self ..))).mpr rfl]
  rfl

section
attribute [local irreducible] hubProgram

private theorem getElem_proof_irrel {α : Type} (xs : List α) (m : Nat)
    (h₁ h₂ : m < xs.length) : xs[m]'h₁ = xs[m]'h₂ := rfl

theorem templateArms_filter_eq (F : Formula n) (k : RoutedOpIndex F) (t : Tag (Name F)) :
    (routedTemplateArms (scheduledAtOp F k)).filter (fun a => decide (a.tag = t)) =
      match findMappedPort id ((routedProgram F).get k) t with
      | none => []
      | some i => [hitArm F ⟨k, i⟩] := by
  have hs := scheduledAtOp_mem F k
  have hsep : Separated ((routedProgram F).get k) :=
    routedProgram_separated F _ (List.getElem_mem k.isLt)
  cases hf : findMappedPort id ((routedProgram F).get k) t with
  | none =>
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simp only [decide_eq_true_eq]
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ha
    have hm' : m < slotCount ((routedProgram F).get k) + 1 := by
      rw [← scheduledAtOp_op F k, ← routedTemplateArms_length hs]
      exact hm
    have heq : (routedTemplateArms (scheduledAtOp F k))[m]'hm = hitArm F ⟨k, ⟨m, hm'⟩⟩ :=
      getElem_proof_irrel (routedTemplateArms (scheduledAtOp F k)) m hm _
    rw [heq, hitArm_tag F ⟨k, ⟨m, hm'⟩⟩]
    exact Ne.symm (findMappedPort_eq_none id ((routedProgram F).get k) t hf ⟨m, hm'⟩)
  | some i =>
    have hndAll := hubProgram_templateArms_nodup F
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hs
    have hndRow : (routedTemplateArms (scheduledAtOp F k)).Nodup := by
      rw [hsplit, List.flatMap_append, List.flatMap_cons] at hndAll
      exact (List.pairwise_append.mp (List.pairwise_append.mp hndAll).2.1).1
    apply filter_eq_singleton_of_nodup hndRow (hitArm_mem_templateArms F ⟨k, i⟩)
    intro a hmem
    simp only [decide_eq_true_eq]
    have hiTag : (hitArm F ⟨k, i⟩).tag = t :=
      (hitArm_tag F ⟨k, i⟩).trans (findMappedPort_eq_some id ((routedProgram F).get k) t hf)
    constructor
    · intro hat
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hmem
      have hm' : m < slotCount ((routedProgram F).get k) + 1 := by
        rw [← scheduledAtOp_op F k, ← routedTemplateArms_length hs]
        exact hm
      have heq : (routedTemplateArms (scheduledAtOp F k))[m]'hm = hitArm F ⟨k, ⟨m, hm'⟩⟩ :=
        getElem_proof_irrel (routedTemplateArms (scheduledAtOp F k)) m hm _
      have htagM : patchSlots ((routedProgram F).get k) ⟨m, hm'⟩ = t := by
        rw [heq, hitArm_tag F ⟨k, ⟨m, hm'⟩⟩] at hat
        exact hat
      have htagI : patchSlots ((routedProgram F).get k) i = t :=
        findMappedPort_eq_some id ((routedProgram F).get k) t hf
      have hmi : (⟨m, hm'⟩ : Fin (slotCount ((routedProgram F).get k) + 1)) = i :=
        hsep _ _ (htagM.trans htagI.symm)
      rw [heq, hmi]
    · rintro rfl; exact hiTag

end

private theorem filterMap_map_eq_flatMap {α β γ : Type} (xs : List α)
    (f : α → Option β) (g : β → γ) :
    (xs.filterMap f).map g = xs.flatMap (fun a => match f a with | none => [] | some b => [g b]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.flatMap_cons]
    cases f x with
    | none => simpa using ih
    | some b => simpa using ih

private theorem filter_flatMap {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    (xs.flatMap f).filter p = xs.flatMap (fun a => (f a).filter p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.filter_append, ih]

/-- Master hit-arm identity: mapping `hitArm F` over the installation-order hit list
`routedHits F t` yields the exact filter of `(hubProgram F).flatMap routedTemplateArms`
by `a.tag = t`. -/
theorem routedHits_map_hitArm (F : Formula n) (t : Tag (Name F)) :
    (routedHits F t).map (hitArm F) =
      ((hubProgram F).flatMap routedTemplateArms).filter (fun a => decide (a.tag = t)) := by
  rw [routedHits_eq_id, slotHits_eq_filterMap, filterMap_map_eq_flatMap]
  have hfin : (List.finRange (routedProgram F).length).map (scheduledAtOp F) = hubProgram F := by
    apply List.ext_getElem
    · simp [routed_hubProgram_length F]
    · intro i _ _
      simp [scheduledAtOp]
  rw [← hfin, List.flatMap_map, filter_flatMap]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro k _
  rw [templateArms_filter_eq F k t]
  cases findMappedPort id ((routedProgram F).get k) t <;> rfl

theorem routedHits_eq_map_armHit (F : Formula n) (t : Tag (Name F)) (xs : List (Arm F))
    (h : (routedHits F t).map (hitArm F) = xs) :
    routedHits F t = xs.map (armHit F) := by
  rw [← h, List.map_map]
  simp [Function.comp_def, armHit_hitArm]

theorem routedHits_reverse_eq_map_armHit (F : Formula n) (t : Tag (Name F)) (xs : List (Arm F))
    (h : ((routedHits F t).reverse).map (hitArm F) = xs) :
    (routedHits F t).reverse = xs.map (armHit F) := by
  rw [← h, List.map_map]
  simp [Function.comp_def, armHit_hitArm]

/-! ### Exact `ScheduledHub` and template port index of `armHit F a` for every `Arm F` -/

theorem scheduledAtOp_armHit_of_mem (F : Formula n) {s : ScheduledHub F} (hs : s ∈ hubProgram F)
    {i : Fin (slotCount s.op + 1)} {a : Arm F}
    (ha : (routedTemplateArms s)[i.val]'(by rw [routedTemplateArms_length hs]; exact i.isLt) = a) :
    scheduledAtOp F (armHit F a).index = s ∧
    (armHit F a).port.val = i.val := by
  obtain ⟨m, hm, hsm⟩ := List.getElem_of_mem hs
  let k : RoutedOpIndex F := ⟨m, by rw [← routed_hubProgram_length F]; exact hm⟩
  have hsk : scheduledAtOp F k = s := hsm
  have hop : (routedProgram F).get k = s.op := (scheduledAtOp_op F k).symm.trans (congrArg ScheduledHub.op hsk)
  let p : Fin (slotCount ((routedProgram F).get k) + 1) := i.cast (by rw [hop])
  have hitEq : hitArm F ⟨k, p⟩ = a := by
    unfold hitArm
    dsimp only [p]
    simp only [hsk]
    exact ha
  have hEq : armHit F a = ⟨k, p⟩ := ((armHit_unique F a ⟨k, p⟩).mp hitEq).symm
  rw [hEq]
  exact ⟨hsk, rfl⟩

theorem armHit_slab_one (F : Formula n) (j : Fin (columns F)) (o : Occurrence F)
    (hp : Packet.one o ∈ slabPackets F j.val) :
    (scheduledAtOp F (armHit F (.slab j o false)).index = slabHub j (.one o) ∧
      (armHit F (.slab j o false)).port.val = 0) ∧
    (scheduledAtOp F (armHit F (.slab j o true)).index = slabHub j (.one o) ∧
      (armHit F (.slab j o true)).port.val = 1) := by
  have hs : slabHub j (.one o) ∈ hubProgram F := by
    simp only [hubProgram, List.mem_append, List.mem_flatMap, bySlab, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨j, List.mem_ofFn.mpr ⟨j, rfl⟩, .one o, hp, rfl⟩))
  constructor
  · exact scheduledAtOp_armHit_of_mem F hs (i := ⟨0, by change 0 < 2; omega⟩) (by
      by_cases even : j.val % 2 = 0 <;> simp [routedTemplateArms, slabHub, packetArms, Packet.op, even])
  · exact scheduledAtOp_armHit_of_mem F hs (i := ⟨1, by change 1 < 2; omega⟩) (by
      by_cases even : j.val % 2 = 0 <;> simp [routedTemplateArms, slabHub, packetArms, Packet.op, even])

theorem armHit_slab_pair_even (F : Formula n) (j : Fin (columns F)) (heven : j.val % 2 = 0)
    (a b : Occurrence F) (hp : Packet.pair a b ∈ slabPackets F j.val) :
    (scheduledAtOp F (armHit F (.slab j a false)).index = slabHub j (.pair a b) ∧
      (armHit F (.slab j a false)).port.val = 0) ∧
    (scheduledAtOp F (armHit F (.slab j b false)).index = slabHub j (.pair a b) ∧
      (armHit F (.slab j b false)).port.val = 1) ∧
    (scheduledAtOp F (armHit F (.slab j a true)).index = slabHub j (.pair a b) ∧
      (armHit F (.slab j a true)).port.val = 2) ∧
    (scheduledAtOp F (armHit F (.slab j b true)).index = slabHub j (.pair a b) ∧
      (armHit F (.slab j b true)).port.val = 3) := by
  have hs : slabHub j (.pair a b) ∈ hubProgram F := by
    simp only [hubProgram, List.mem_append, List.mem_flatMap, bySlab, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨j, List.mem_ofFn.mpr ⟨j, rfl⟩, .pair a b, hp, rfl⟩))
  have hodd : j.val % 2 ≠ 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact scheduledAtOp_armHit_of_mem F hs (i := ⟨0, by change 0 < 4; omega⟩) (by
      simp [routedTemplateArms, slabHub, packetArms, heven, hodd])
  · exact scheduledAtOp_armHit_of_mem F hs (i := ⟨1, by change 1 < 4; omega⟩) (by
      simp [routedTemplateArms, slabHub, packetArms, heven, hodd])
  · exact scheduledAtOp_armHit_of_mem F hs (i := ⟨2, by change 2 < 4; omega⟩) (by
      simp [routedTemplateArms, slabHub, packetArms, heven, hodd])
  · exact scheduledAtOp_armHit_of_mem F hs (i := ⟨3, by change 3 < 4; omega⟩) (by
      simp [routedTemplateArms, slabHub, packetArms, heven, hodd])

theorem armHit_slab_pair_odd (F : Formula n) (j : Fin (columns F)) (hodd : j.val % 2 = 1)
    (a b : Occurrence F) (hp : Packet.pair a b ∈ slabPackets F j.val) :
    (scheduledAtOp F (armHit F (.slab j a false)).index = slabHub j (.pair a b) ∧
      (armHit F (.slab j a false)).port.val = 0) ∧
    (scheduledAtOp F (armHit F (.slab j b true)).index = slabHub j (.pair a b) ∧
      (armHit F (.slab j b true)).port.val = 1) ∧
    (scheduledAtOp F (armHit F (.slab j a true)).index = slabHub j (.pair a b) ∧
      (armHit F (.slab j a true)).port.val = 2) ∧
    (scheduledAtOp F (armHit F (.slab j b false)).index = slabHub j (.pair a b) ∧
      (armHit F (.slab j b false)).port.val = 3) := by
  have hs : slabHub j (.pair a b) ∈ hubProgram F := by
    simp only [hubProgram, List.mem_append, List.mem_flatMap, bySlab, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨j, List.mem_ofFn.mpr ⟨j, rfl⟩, .pair a b, hp, rfl⟩))
  have heven : j.val % 2 ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact scheduledAtOp_armHit_of_mem F hs (i := ⟨0, by change 0 < 4; omega⟩) (by
      simp [routedTemplateArms, slabHub, packetArms, Packet.op, heven, hodd])
  · exact scheduledAtOp_armHit_of_mem F hs (i := ⟨1, by change 1 < 4; omega⟩) (by
      simp [routedTemplateArms, slabHub, packetArms, Packet.op, heven, hodd])
  · exact scheduledAtOp_armHit_of_mem F hs (i := ⟨2, by change 2 < 4; omega⟩) (by
      simp [routedTemplateArms, slabHub, packetArms, Packet.op, heven, hodd])
  · exact scheduledAtOp_armHit_of_mem F hs (i := ⟨3, by change 3 < 4; omega⟩) (by
      simp [routedTemplateArms, slabHub, packetArms, Packet.op, heven, hodd])

theorem armHit_fan (F : Formula n) (o : Occurrence F) :
    (scheduledAtOp F (armHit F (.fan o false)).index = fanHub F o ∧
      (armHit F (.fan o false)).port.val = 0) ∧
    (scheduledAtOp F (armHit F (.fan o true)).index = fanHub F o ∧
      (armHit F (.fan o true)).port.val = 1) := by
  have hs : fanHub F o ∈ hubProgram F := by
    simp only [hubProgram, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨o, List.mem_reverse.mpr ((grouped_perm F).mem_iff.mpr (Base.occurrences_all F o)), rfl⟩))
  exact ⟨scheduledAtOp_armHit_of_mem F hs (i := ⟨0, by change 0 < 2; omega⟩) rfl,
         scheduledAtOp_armHit_of_mem F hs (i := ⟨1, by change 1 < 2; omega⟩) rfl⟩

theorem armHit_var (F : Formula n) (x : Fin n) (b : Bool) :
    scheduledAtOp F (armHit F (.var x b)).index = varHub F x ∧
    (armHit F (.var x b)).port.val = if b then 0 else 1 := by
  have hs : varHub F x ∈ hubProgram F := by
    simp only [hubProgram, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨x, List.mem_ofFn.mpr ⟨x, rfl⟩, rfl⟩)
  cases b with
  | true => exact scheduledAtOp_armHit_of_mem F hs (i := ⟨0, by change 0 < 2; omega⟩) rfl
  | false => exact scheduledAtOp_armHit_of_mem F hs (i := ⟨1, by change 1 < 2; omega⟩) rfl

theorem armHit_spare (F : Formula n) (b : Bool) :
    scheduledAtOp F (armHit F (.spare b)).index = spareHub F ∧
    (armHit F (.spare b)).port.val = if b then 0 else 1 := by
  have hs : spareHub F ∈ hubProgram F := by
    simp only [hubProgram, List.mem_append, List.mem_singleton]
    exact Or.inr trivial
  cases b with
  | true => exact scheduledAtOp_armHit_of_mem F hs (i := ⟨0, by change 0 < 2; omega⟩) rfl
  | false => exact scheduledAtOp_armHit_of_mem F hs (i := ⟨1, by change 1 < 2; omega⟩) rfl

/-! ### Exact classification of `routedHits F t` across all slot families -/

private theorem routedHits_singleton_of_unique_arm (F : Formula n) (t : Tag (Name F)) (a₀ : Arm F)
    (uniq : ∀ a : Arm F, a.tag = t ↔ a = a₀) :
    routedHits F t = [armHit F a₀] := by
  apply routedHits_eq_map_armHit F t [a₀]
  rw [routedHits_map_hitArm]
  apply filter_eq_singleton_of_nodup (hubProgram_templateArms_nodup F)
    (arm_mem_hubProgram_templateArms F a₀)
  intro a _
  simp only [decide_eq_true_eq]
  exact uniq a

private theorem routedHits_nil_of_no_arm (F : Formula n) (t : Tag (Name F))
    (noneArm : ∀ a : Arm F, a.tag ≠ t) :
    routedHits F t = [] := by
  apply routedHits_eq_map_armHit F t []
  rw [routedHits_map_hitArm]
  apply List.filter_eq_nil_iff.mpr
  intro a _
  simp [noneArm a]

/-- Clause bypass slot `(.literal c j, false)`: hit uniquely by `.slab (firstCol F) (c, j) false`. -/
theorem routedHits_clause_bypass (F : Formula n) (c : Fin F.length) (j : Fin 3) :
    routedHits F (.literal c j, false) = [armHit F (.slab (firstCol F) (c, j) false)] := by
  apply routedHits_singleton_of_unique_arm
  intro a
  cases a with
  | slab col o east =>
    cases east with
    | true => simp [Arm.tag, spanLink]
    | false =>
      simp only [Arm.tag, spanLink, Prod.mk.injEq, and_true]
      unfold prior
      split
      next hz =>
        constructor
        · intro eqv
          have hc := (Base.Branch.literal.inj eqv).1
          have hj := (Base.Branch.literal.inj eqv).2
          have hcol : col = firstCol F := Fin.ext hz
          have ho : o = (c, j) := Prod.ext hc hj
          rw [hcol, ho]
        · rintro ⟨⟩; rfl
      next hnz =>
        constructor
        · intro eqv; cases eqv
        · intro eqv
          cases eqv
          exact False.elim (hnz rfl)
  | fan o east => cases east <;> simp [Arm.tag, fanLink]
  | var x b => simp [Arm.tag]
  | spare b => simp [Arm.tag]

/-- Clause inner edge `(.literal c j, true)`: untouched by `routedProgram F`. -/
theorem routedHits_clause_inner (F : Formula n) (c : Fin F.length) (j : Fin 3) :
    routedHits F (.literal c j, true) = [] := by
  apply routedHits_nil_of_no_arm
  intro a
  cases a with
  | slab col o east => cases east <;> simp [Arm.tag, spanLink]
  | fan o east => cases east <;> simp [Arm.tag, fanLink]
  | var x b => simp [Arm.tag]
  | spare b => simp [Arm.tag]

/-- Relay east slot `(.relay (relayId F j o), true)`: hit uniquely by `.slab j o true`. -/
theorem routedHits_relay_east (F : Formula n) (j : Fin (columns F)) (o : Occurrence F) :
    routedHits F (.relay (relayId F j o), true) = [armHit F (.slab j o true)] := by
  apply routedHits_singleton_of_unique_arm
  intro a
  cases a with
  | slab col o' east =>
    cases east with
    | false => simp [Arm.tag, spanLink]
    | true =>
      simp only [Arm.tag, spanLink, Prod.mk.injEq, and_true]
      constructor
      · intro eqv
        obtain ⟨rfl, rfl⟩ := relayId_injective F (Base.Branch.relay.inj eqv)
        rfl
      · rintro ⟨⟩; rfl
  | fan o' east => cases east <;> simp [Arm.tag, fanLink]
  | var x b => simp [Arm.tag]
  | spare b => simp [Arm.tag]

/-- Relay west slot `(.relay (relayId F j o), false)` for a non-final column `j.val + 1 < columns F`:
hit uniquely by `.slab ⟨j.val + 1, h⟩ o false`. -/
theorem routedHits_relay_west_mid (F : Formula n) (j : Fin (columns F)) (o : Occurrence F)
    (h : j.val + 1 < columns F) :
    routedHits F (.relay (relayId F j o), false) = [armHit F (.slab ⟨j.val + 1, h⟩ o false)] := by
  apply routedHits_singleton_of_unique_arm
  intro a
  cases a with
  | slab col o' east =>
    cases east with
    | true => simp [Arm.tag, spanLink]
    | false =>
      simp only [Arm.tag, spanLink, Prod.mk.injEq, and_true]
      unfold prior
      split
      next hz =>
        constructor
        · intro eqv; cases eqv
        · intro eqv; cases eqv; simp at hz
      next hnz =>
        constructor
        · intro eqv
          obtain ⟨hcol, rfl⟩ := relayId_injective F (Base.Branch.relay.inj eqv)
          have hval : col.val - 1 = j.val := congrArg Fin.val hcol
          have hce : col = ⟨j.val + 1, h⟩ := Fin.ext (by change col.val = j.val + 1; omega)
          rw [hce]
        · intro eqv
          cases eqv
          have hsub : (⟨j.val + 1 - 1, by omega⟩ : Fin (columns F)) = j := Fin.ext (by simp)
          rw [hsub]
  | fan o' east =>
    cases east with
    | true => simp [Arm.tag, fanLink]
    | false =>
      simp only [Arm.tag, fanLink, Prod.mk.injEq, and_true]
      constructor
      · intro eqv
        obtain ⟨hcol, _⟩ := relayId_injective F (Base.Branch.relay.inj eqv)
        have hval : (lastCol F).val = j.val := congrArg Fin.val hcol
        dsimp [lastCol] at hval
        omega
      · intro eqv; cases eqv
  | var x b => simp [Arm.tag]
  | spare b => simp [Arm.tag]

/-- Relay west slot `(.relay (relayId F j o), false)` at the final column `¬ (j.val + 1 < columns F)`:
hit uniquely by `.fan o false`. -/
theorem routedHits_relay_west_last (F : Formula n) (j : Fin (columns F)) (o : Occurrence F)
    (h : ¬ j.val + 1 < columns F) :
    routedHits F (.relay (relayId F j o), false) = [armHit F (.fan o false)] := by
  have hjLast : j = lastCol F := Fin.ext (by have := j.isLt; dsimp [lastCol]; omega)
  apply routedHits_singleton_of_unique_arm
  intro a
  cases a with
  | slab col o' east =>
    cases east with
    | true => simp [Arm.tag, spanLink]
    | false =>
      simp only [Arm.tag, spanLink, Prod.mk.injEq, and_true]
      unfold prior
      split
      · constructor
        · intro eqv; cases eqv
        · intro eqv; cases eqv
      · constructor
        · intro eqv
          obtain ⟨hcol, _⟩ := relayId_injective F (Base.Branch.relay.inj eqv)
          have hval : col.val - 1 = j.val := congrArg Fin.val hcol
          have hlt := col.isLt
          omega
        · intro eqv; cases eqv
  | fan o' east =>
    cases east with
    | true => simp [Arm.tag, fanLink]
    | false =>
      simp only [Arm.tag, fanLink, Prod.mk.injEq, and_true]
      constructor
      · intro eqv
        obtain ⟨_, rfl⟩ := relayId_injective F (Base.Branch.relay.inj eqv)
        rfl
      · intro eqv
        cases eqv
        rw [hjLast]
  | var x b => simp [Arm.tag]
  | spare b => simp [Arm.tag]

/-- Upper variable complement slot `(.variable x b, false)`: hit uniquely by `.var x b`. -/
theorem routedHits_variable_upper (F : Formula n) (x : Fin n) (b : Bool) :
    routedHits F (.variable x b, false) = [armHit F (.var x b)] := by
  apply routedHits_singleton_of_unique_arm
  intro a
  cases a with
  | slab col o east =>
    cases east with
    | true => simp [Arm.tag, spanLink]
    | false =>
      simp only [Arm.tag, spanLink, Prod.mk.injEq, and_true]
      unfold prior
      split <;> simp
  | fan o east => cases east <;> simp [Arm.tag, fanLink]
  | var x' b' =>
    simp only [Arm.tag, Prod.mk.injEq, and_true]
    constructor
    · intro eqv
      obtain ⟨rfl, rfl⟩ := Base.Branch.variable.inj eqv
      rfl
    · rintro ⟨⟩; rfl
  | spare b' => simp [Arm.tag]

/-- Lower variable fan slot `(.variable x b, true)` in installation order:
handles unused literals (0 hits), unique literals (1 hit), and repeated literals (arbitrary hits). -/
theorem routedHits_variable_lower_install (F : Formula n) (x : Fin n) (b : Bool) :
    (routedHits F (.variable x b, true)).map (hitArm F) =
      ((grouped F).reverse.filter (fun o => decide (target F o = (x, b)))).map
        (fun o => Arm.fan o true) := by
  rw [routedHits_map_hitArm]
  simp only [hubProgram, List.flatMap_append, List.filter_append]
  have hSlabs :
      (((List.finRange (columns F)).flatMap (bySlab F)).flatMap routedTemplateArms).filter
        (fun a => decide (a.tag = (.variable x b, true))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨s, hs, has⟩ := List.mem_flatMap.mp ha
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hs
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hj
    have has' : a ∈ (slabHub j p).arms := (routedTemplateArms_perm_arms _).mem_iff.mp has
    cases p with
    | one o =>
      simp only [slabHub, packetArms, List.mem_cons, List.not_mem_nil, or_false] at has'
      rcases has' with rfl | rfl <;> simp [Arm.tag, spanLink]
    | pair u v =>
      cases hodd : (j.val % 2 == 1) <;>
        simp only [slabHub, packetArms, hodd, Bool.false_eq_true, if_true, if_false,
          List.mem_cons, List.not_mem_nil, or_false] at has' <;>
        rcases has' with rfl | rfl | rfl | rfl <;> simp [Arm.tag, spanLink]
  have hVars :
      (((List.finRange n).map (varHub F)).flatMap routedTemplateArms).filter
        (fun a => decide (a.tag = (.variable x b, true))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨s, hs, has⟩ := List.mem_flatMap.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hs
    simp only [routedTemplateArms, varHub, if_true, List.mem_cons, List.not_mem_nil, or_false] at has
    rcases has with rfl | rfl <;> simp [Arm.tag]
  have hSpare :
      (([spareHub F]).flatMap routedTemplateArms).filter
        (fun a => decide (a.tag = (.variable x b, true))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, routedTemplateArms, spareHub,
      if_true, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [Arm.tag]
  have hFans :
      (((grouped F).reverse.map (fanHub F)).flatMap routedTemplateArms).filter
        (fun a => decide (a.tag = (.variable x b, true))) =
      ((grouped F).reverse.filter (fun o => decide (target F o = (x, b)))).map
        (fun o => Arm.fan o true) := by
    rw [List.flatMap_map]
    change (((grouped F).reverse).flatMap (fun o => [Arm.fan o false, Arm.fan o true])).filter
        (fun a => decide (a.tag = (.variable x b, true))) = _
    induction (grouped F).reverse with
    | nil => rfl
    | cons o os ih =>
      simp only [List.flatMap_cons, List.filter_append, List.filter_cons, List.filter_nil,
        List.append_nil, List.cons_append, List.nil_append, ih]
      have hfalse : decide ((Arm.fan o false).tag = (.variable x b, true)) = false := by
        simp [Arm.tag, fanLink]
      have htrue : decide ((Arm.fan o true).tag = (.variable x b, true)) =
          decide (target F o = (x, b)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Arm.tag, fanLink, Prod.mk.injEq, and_true]
        constructor
        · intro eqv
          obtain ⟨hx, hb⟩ := Base.Branch.variable.inj eqv
          exact Prod.ext hx hb
        · intro eqv
          rw [eqv]
      rw [hfalse, htrue]
      cases decide (target F o = (x, b)) <;> simp
  rw [hSlabs, hVars, hSpare, hFans]
  simp

/-- Lower variable fan slot `(.variable x b, true)` in physical source-to-destination order
(reversed installation order): matches `stationArms F false (.variable x b)` exactly via
`PlesnikFanOrder.fan_slot_order` (covering unused, unique, and repeated literals). -/
theorem routedHits_variable_lower (F : Formula n) (x : Fin n) (b : Bool) :
    (routedHits F (.variable x b, true)).reverse =
      (stationArms F false (.variable x b)).map (armHit F) := by
  apply routedHits_reverse_eq_map_armHit
  rw [List.map_reverse, routedHits_variable_lower_install F x b]
  exact fan_slot_order F x b

/-- Upper spare slot `(.spare b, false)`: hit uniquely by `.spare b`. -/
theorem routedHits_spare_upper (F : Formula n) (b : Bool) :
    routedHits F (.spare b, false) = [armHit F (.spare b)] := by
  apply routedHits_singleton_of_unique_arm
  intro a
  cases a with
  | slab col o east =>
    cases east with
    | true => simp [Arm.tag, spanLink]
    | false =>
      simp only [Arm.tag, spanLink, Prod.mk.injEq, and_true]
      unfold prior
      split <;> simp
  | fan o east => cases east <;> simp [Arm.tag, fanLink]
  | var x b' => simp [Arm.tag]
  | spare b' =>
    simp only [Arm.tag, Prod.mk.injEq, and_true]
    constructor
    · intro eqv; exact congrArg Arm.spare (Base.Branch.spare.inj eqv)
    · rintro ⟨⟩; rfl

/-- Lower spare slot `(.spare b, true)`: untouched by `routedProgram F`. -/
theorem routedHits_spare_lower (F : Formula n) (b : Bool) :
    routedHits F (.spare b, true) = [] := by
  apply routedHits_nil_of_no_arm
  intro a
  cases a with
  | slab col o east => cases east <;> simp [Arm.tag, spanLink]
  | fan o east => cases east <;> simp [Arm.tag, fanLink]
  | var x b' => simp [Arm.tag]
  | spare b' => simp [Arm.tag]

/-! ### Unified `railSlot` matching for all ordinary (non-clause) rails and both sides -/

/-- The exact original slot `Tag (Name F)` corresponding to side `top` of any
non-clause rail station `r : Rail F`.
- On a relay `(j, o)`, `active top j` maps `top = true` to `true` on even columns
  and to `false` on odd columns (bijectively matching the two parallel slots).
- On a variable `(x, b)` or spare `b`, `top = true` is the `false` slot and
  `top = false` is the `true` slot. -/
def railSlot (F : Formula n) (top : Bool) : (r : Rail F) → (∀ c, r ≠ .clause c) → Tag (Name F)
  | .clause c, h => False.elim (h c rfl)
  | .relay j o, _ => (.relay (relayId F j o), active top j)
  | .variable x b, _ => (.variable x b, !top)
  | .spare b, _ => (.spare b, !top)

/-- Unified unconditional hit-order theorem for EVERY ordinary (non-clause) rail
`r : Rail F` and BOTH sides `top : Bool` (upper/lower, even/odd relay including
`lastCol`, unused/unique/repeated literal, and spare). -/
theorem routedHits_railSlot (F : Formula n) (top : Bool) (r : Rail F)
    (ordinary : ∀ c, r ≠ .clause c) :
    (routedHits F (railSlot F top r ordinary)).reverse =
      (stationArms F top r).map (armHit F) := by
  cases r with
  | clause c => exact False.elim (ordinary c rfl)
  | relay j o =>
    dsimp only [railSlot]
    cases hact : active top j with
    | true =>
      rw [routedHits_relay_east F j o]
      simp [stationArms, hact]
    | false =>
      by_cases hlt : j.val + 1 < columns F
      · rw [routedHits_relay_west_mid F j o hlt]
        simp [stationArms, hact, hlt]
      · rw [routedHits_relay_west_last F j o hlt]
        simp [stationArms, hact, hlt]
  | «variable» x b =>
    cases top with
    | true =>
      simp only [railSlot, Bool.not_true, stationArms, if_true, List.map_cons, List.map_nil]
      rw [routedHits_variable_upper F x b]
      rfl
    | false =>
      simp only [railSlot, Bool.not_false]
      exact routedHits_variable_lower F x b
  | spare b =>
    cases top with
    | true =>
      simp only [railSlot, Bool.not_true, stationArms, if_true, List.map_cons, List.map_nil]
      rw [routedHits_spare_upper F b]
      rfl
    | false =>
      simp only [railSlot, Bool.not_false, stationArms, Bool.false_eq_true, if_false, List.map_nil]
      rw [routedHits_spare_lower F b]
      rfl

/-- Arm-level form of `routedHits_railSlot`: reversing `routedHits` and reading `hitArm F`
recovers `stationArms F top r` in exact physical source-to-destination order. -/
theorem routedHits_railSlot_arms (F : Formula n) (top : Bool) (r : Rail F)
    (ordinary : ∀ c, r ≠ .clause c) :
    ((routedHits F (railSlot F top r ordinary)).reverse).map (hitArm F) =
      stationArms F top r := by
  rw [routedHits_railSlot F top r ordinary, List.map_map]
  simp [Function.comp_def, hitArm_armHit]

/-- `ScheduledHub` list on lower variable fan slots in physical source-to-destination order:
matches the filtered `occurrences F` list with `fanHub F` and port `1` on every occurrence. -/
theorem routedHits_variable_lower_hubs (F : Formula n) (x : Fin n) (b : Bool) :
    ((routedHits F (.variable x b, true)).reverse).map (fun h => (scheduledAtOp F h.index, h.port.val)) =
      ((occurrences F).filter (fun o => decide (target F o = (x, b)))).map (fun o => (fanHub F o, 1)) := by
  rw [routedHits_variable_lower F x b]
  simp only [stationArms, Bool.false_eq_true, if_false, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro o _
  have hf := (armHit_fan F o).2
  exact Prod.ext hf.1 hf.2

/-- Complete classification of `routedHits F t` for an arbitrary slot `t : Tag (Name F)`. -/
theorem routedHits_classify (F : Formula n) (t : Tag (Name F)) :
    match t with
    | (.literal c j, false) =>
        routedHits F t = [armHit F (.slab (firstCol F) (c, j) false)]
    | (.literal _ _, true) =>
        routedHits F t = []
    | (.relay idx, s) =>
        let p := (relayNames F).get idx
        let top := ((p.1.val % 2 == 0) == s)
        (routedHits F t).reverse = (stationArms F top (.relay p.1 p.2)).map (armHit F)
    | (.variable x b, s) =>
        (routedHits F t).reverse = (stationArms F (!s) (.variable x b)).map (armHit F)
    | (.spare b, s) =>
        (routedHits F t).reverse = (stationArms F (!s) (.spare b)).map (armHit F) := by
  rcases t with ⟨u, s⟩
  cases u with
  | literal c j =>
    cases s with
    | false => exact routedHits_clause_bypass F c j
    | true => exact routedHits_clause_inner F c j
  | relay idx =>
    dsimp only
    let p := (relayNames F).get idx
    have hidx : relayId F p.1 p.2 = idx := by
      have hit : (relayNames F)[(relayId F p.1 p.2).val] = (relayNames F)[idx.val] :=
        relay_lookup F p.1 p.2
      apply Fin.ext
      by_cases same : (relayId F p.1 p.2).val = idx.val
      · exact same
      · have ord : (relayId F p.1 p.2).val < idx.val ∨ idx.val < (relayId F p.1 p.2).val := by omega
        rcases ord with lt | gt
        · exact False.elim (List.pairwise_iff_getElem.mp (relay_names_unique F) _ _
            (relayId F p.1 p.2).isLt idx.isLt lt hit)
        · exact False.elim (List.pairwise_iff_getElem.mp (relay_names_unique F) _ _
            idx.isLt (relayId F p.1 p.2).isLt gt hit.symm)
    have hact : active ((p.1.val % 2 == 0) == s) p.1 = s := by
      unfold active
      cases (p.1.val % 2 == 0) <;> cases s <;> rfl
    have hslot : railSlot F ((p.1.val % 2 == 0) == s) (.relay p.1 p.2) (fun _ h => by cases h) =
        (.relay idx, s) := by
      simp [railSlot, hidx, hact]
    simpa [hslot] using routedHits_railSlot F ((p.1.val % 2 == 0) == s) (.relay p.1 p.2)
      (fun _ h => by cases h)
  | «variable» x b =>
    cases s with
    | false =>
      simpa [railSlot] using routedHits_railSlot F true (.variable x b) (fun _ h => by cases h)
    | true =>
      simpa [railSlot] using routedHits_railSlot F false (.variable x b) (fun _ h => by cases h)
  | spare b =>
    cases s with
    | false =>
      simpa [railSlot] using routedHits_railSlot F true (.spare b) (fun _ h => by cases h)
    | true =>
      simpa [railSlot] using routedHits_railSlot F false (.spare b) (fun _ h => by cases h)

end DiceReduction.Plesnik.Layout

