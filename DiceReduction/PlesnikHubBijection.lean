import DiceReduction.PlesnikSurface
import DiceReduction.PlesnikHubOrder

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation SlotGraph PortGraphs

/-!
# Explicit Bijection Between Geometric Hubs and Routed Program Operations

Every geometric hub index `h : HubIndex F` (indexing `hubRows F`, the star
centers of the two-page spine after spoke contraction) matches a unique
operation index `k : OpIndex F := Fin (routedProgram F).length` in
`routedProgram F` (and `hubProgram F`).

This module establishes:
1. An explicit, computable bijection `hubToOp F : HubIndex F → OpIndex F` with
   inverse `opToHub F : OpIndex F → HubIndex F` (also bundled as `hubBijection F`),
   together with uniqueness by hub identity, star info, boundary arm order, or
   even a single shared arm.
2. Exact correspondence of crossing/single kind (`isCrossingOp`) and hub
   degree (4 arms / 8 doubled ports vs 2 arms / 4 doubled ports).
3. Exact equality (not merely multiset/permutation equality) between the
   actual oriented boundary arm list `(hubRows F).get h` and
   `(scheduledAt F (hubToOp F h)).boundary`.
4. Exact matching of the doubled-port name list before and after binding
   (`hubBindOrder`), up to reflection on upper hubs and the two-position
   rotation on lower crossing hubs, both at the `Tag (Name F) × Bool` level
   (matching `portTags (routedOp F (hubToOp F h))`) and at the actual
   `RealDart F` level (`hubRing F p h`) installed by `installHub` / `hubPiece`.
-/

/-- Underlying `Arm F` carried by an `ArmId F`. -/
def armVal {F : Formula n} : ArmId F → Arm F :=
  Sum.elim Subtype.val Subtype.val

/-- Canonical lift of an `Arm F` to its unique side in `ArmId F`. -/
def armId {F : Formula n} (a : Arm F) : ArmId F :=
  if h : a.top = true then
    .inl ⟨a, (arm_on_page a true).mpr h⟩
  else
    .inr ⟨a, (arm_on_page a false).mpr (Bool.eq_false_iff.mpr h)⟩

theorem armVal_armId {F : Formula n} (a : Arm F) : armVal (armId a) = a := by
  unfold armId
  split <;> rfl

theorem armId_armVal {F : Formula n} (a : ArmId F) : armId (armVal a) = a := by
  rcases a with ⟨x, hx⟩ | ⟨x, hx⟩
  · have ht : x.top = true := (arm_on_page x true).mp hx
    simp [armVal, armId, ht]
  · have hf : x.top = false := (arm_on_page x false).mp hx
    simp [armVal, armId, hf]

theorem topArm_armId {F : Formula n} (a : Arm F) : topArm (armId a) = a.top := by
  by_cases h : a.top = true
  · simp [armId, topArm, h]
  · have hf : a.top = false := Bool.eq_false_iff.mpr h
    simp [armId, topArm, hf]

theorem armVal_top {F : Formula n} (a : ArmId F) : (armVal a).top = topArm a := by
  rcases a with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact (arm_on_page x true).mp hx
  · exact (arm_on_page x false).mp hx

theorem armId_injective {F : Formula n} {a b : Arm F} (h : armId a = armId b) : a = b := by
  simpa [armVal_armId] using congrArg armVal h

theorem armVal_injective {F : Formula n} {a b : ArmId F} (h : armVal a = armVal b) : a = b := by
  simpa [armId_armVal] using congrArg armId h

/-! ### List indexing helpers for `Nodup` lists -/

private theorem getElem_idxOf_of_mem [DecidableEq α] {xs : List α} {a : α} (mem : a ∈ xs) :
    xs[xs.idxOf a]'(List.idxOf_lt_length mem) = a := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    by_cases eq : x = a
    · subst eq; simp
    · have rest : a ∈ xs := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      have hne : (x == a) = false := beq_eq_false_iff_ne.mpr eq
      simpa [List.idxOf_cons, hne] using ih rest

private theorem idxOf_getElem_of_nodup [DecidableEq α] {xs : List α} (nd : xs.Nodup)
    (i : Nat) (hi : i < xs.length) : xs.idxOf xs[i] = i := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    cases i with
    | zero => simp
    | succ k =>
      have hk : k < xs.length := Nat.lt_of_succ_lt_succ hi
      have ne : x ≠ xs[k] := fun eq => fresh (eq ▸ List.getElem_mem hk)
      have hne : (x == xs[k]) = false := beq_eq_false_iff_ne.mpr ne
      simpa [List.idxOf_cons, hne] using ih tail k hk

private theorem eq_of_nodup_getElem {xs : List α} (nd : xs.Nodup) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (eq : xs[i] = xs[j]) : i = j := by
  by_cases same : i = j
  · exact same
  · have ord : i < j ∨ j < i := by omega
    rcases ord with lt | gt
    · exact False.elim (List.pairwise_iff_getElem.mp nd i j hi hj lt eq)
    · exact False.elim (List.pairwise_iff_getElem.mp nd j i hj hi gt eq.symm)

private theorem nodup_flatMap_disjoint {f : α → List β} {xs : List α}
    (nd : (xs.flatMap f).Nodup) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    {b : β} (hbi : b ∈ f xs[i]) (hbj : b ∈ f xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.Nodup, List.pairwise_append] at nd
    obtain ⟨_, tail, disj⟩ := nd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ k =>
        have hk : k < xs.length := Nat.lt_of_succ_lt_succ hj
        have mem : b ∈ xs.flatMap f := List.mem_flatMap.mpr ⟨xs[k], List.getElem_mem hk, hbj⟩
        exact False.elim (disj b hbi b mem rfl)
    | succ k =>
      cases j with
      | zero =>
        have hk : k < xs.length := Nat.lt_of_succ_lt_succ hi
        have mem : b ∈ xs.flatMap f := List.mem_flatMap.mpr ⟨xs[k], List.getElem_mem hk, hbi⟩
        exact False.elim (disj b hbj b mem rfl)
      | succ m =>
        exact congrArg Nat.succ (ih tail (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hbi hbj)

private theorem flatMap_congr {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem getElem_map_append_left {xs : List α} {ys : List β} (f : α → γ) (g : β → γ)
    {i : Nat} (hi : i < xs.length) (hlt : i < (xs.map f ++ ys.map g).length) :
    (xs.map f ++ ys.map g)[i]'hlt = f xs[i] := by
  rw [List.getElem_append_left (by simp [hi]), List.getElem_map]

private theorem getElem_map_append_right {xs : List α} {ys : List β} (f : α → γ) (g : β → γ)
    {i : Nat} (hge : xs.length ≤ i) (hlt : i < (xs.map f ++ ys.map g).length) :
    (xs.map f ++ ys.map g)[i]'hlt =
      g (ys[i - xs.length]'(by simp at hlt; omega)) := by
  have hge' : (xs.map f).length ≤ i := by simpa using hge
  rw [List.getElem_append_right hge', List.getElem_map]
  simp only [List.length_map]

/-! ### Operation indices and combined star list -/

/-- Index of an operation in `routedProgram F`. -/
abbrev OpIndex (F : Formula n) := Fin (routedProgram F).length

/-- The operation at index `k` in `routedProgram F`. -/
def routedOp (F : Formula n) (k : OpIndex F) : SlotGraph.Patch (Name F) :=
  (routedProgram F).get k

/-- All stars across the top and bottom rail pages in `hubRows` order. -/
def allStars (F : Formula n) : List (Hub F × List (Arm F)) :=
  (railPage F true).stars ++ (railPage F false).stars

theorem page_stars_length (F : Formula n) (top : Bool) :
    (formulaPage F top).page.stars.length = (railPage F top).stars.length := by
  simpa using congrArg List.length (page_stars_values F top)

theorem hubRows_length (F : Formula n) : (hubRows F).length = (allStars F).length := by
  simp [hubRows, allStars, page_stars_length]

theorem hubProgram_length (F : Formula n) : (hubProgram F).length = (routedProgram F).length := by
  simpa using congrArg List.length (hub_program_ops F)

theorem hubRows_length_eq_hubProgram (F : Formula n) :
    (hubRows F).length = (hubProgram F).length := by
  rw [hubRows_length F]
  simpa [allStars] using (hub_census F).length_eq

theorem hubRows_length_eq_program (F : Formula n) :
    (hubRows F).length = (routedProgram F).length :=
  (hubRows_length_eq_hubProgram F).trans (hubProgram_length F)

/-- The `ScheduledHub` in `hubProgram F` at operation index `k`. -/
def scheduledAt (F : Formula n) (k : OpIndex F) : ScheduledHub F :=
  (hubProgram F)[k.val]'(by rw [hubProgram_length F]; exact k.isLt)

theorem scheduledAt_mem (F : Formula n) (k : OpIndex F) :
    scheduledAt F k ∈ hubProgram F :=
  List.getElem_mem _

theorem scheduledAt_op (F : Formula n) (k : OpIndex F) :
    (scheduledAt F k).op = routedOp F k := by
  have h := congrArg (fun xs => xs[k.val]?) (hub_program_ops F)
  dsimp only at h
  have hk : k.val < (hubProgram F).length := by rw [hubProgram_length F]; exact k.isLt
  rw [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem k.isLt] at h
  exact Option.some.inj h

/-- Whether geometric hub `h : HubIndex F` belongs to the upper page. -/
def hubIsTop (F : Formula n) (h : HubIndex F) : Bool :=
  decide (h.val < (formulaPage F true).page.stars.length)

/-- The star `(hub, arms)` on `railPage` corresponding to geometric hub `h`. -/
def starAt (F : Formula n) (h : HubIndex F) : Hub F × List (Arm F) :=
  (allStars F)[h.val]'(by rw [← hubRows_length F]; exact h.isLt)

theorem starAt_mem_page (F : Formula n) (h : HubIndex F) :
    starAt F h ∈ (railPage F (hubIsTop F h)).stars := by
  unfold starAt hubIsTop
  by_cases lt : h.val < (formulaPage F true).page.stars.length
  · have lt' : h.val < (railPage F true).stars.length := by
      rwa [← page_stars_length F true]
    simp [allStars, lt, List.getElem_append_left lt']
  · have ge' : (railPage F true).stars.length ≤ h.val := by
      rw [← page_stars_length F true]; omega
    simp [allStars, lt, List.getElem_append_right ge']

private theorem hubRows_get_left (F : Formula n) (h : HubIndex F)
    (lt : h.val < (formulaPage F true).page.stars.length) :
    (hubRows F).get h =
      ((formulaPage F true).page.stars[h.val]'lt).2.reverse.map (Sum.inl (β := SiteOn F false)) := by
  simpa only [List.get_eq_getElem] using
    getElem_map_append_left
      (xs := (formulaPage F true).page.stars) (ys := (formulaPage F false).page.stars)
      (fun z => z.2.reverse.map (Sum.inl (β := SiteOn F false)))
      (fun z => z.2.map (Sum.inr (α := SiteOn F true))) lt h.isLt

private theorem hubRows_get_right (F : Formula n) (h : HubIndex F)
    (ge : (formulaPage F true).page.stars.length ≤ h.val)
    (hj : h.val - (formulaPage F true).page.stars.length < (formulaPage F false).page.stars.length) :
    (hubRows F).get h =
      ((formulaPage F false).page.stars[h.val - (formulaPage F true).page.stars.length]'hj).2.map
        (Sum.inr (α := SiteOn F true)) := by
  simpa only [List.get_eq_getElem] using
    getElem_map_append_right
      (xs := (formulaPage F true).page.stars) (ys := (formulaPage F false).page.stars)
      (fun z => z.2.reverse.map (Sum.inl (β := SiteOn F false)))
      (fun z => z.2.map (Sum.inr (α := SiteOn F true))) ge h.isLt

private theorem page_star_snd (F : Formula n) (top : Bool) (i : Nat)
    (hi : i < (formulaPage F top).page.stars.length) (hi' : i < (railPage F top).stars.length) :
    ((formulaPage F top).page.stars[i]'hi).2.map Subtype.val = ((railPage F top).stars[i]'hi').2 := by
  have eq := congrArg (fun xs => xs[i]?) (page_stars_values F top)
  dsimp only at eq
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.map_some'] at eq
  exact congrArg Prod.snd (Option.some.inj eq)

private theorem getElem_congr_snd {xs : List (α × β)} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (eq : i = j) :
    (xs[i]'hi).2 = (xs[j]'hj).2 := by
  subst eq; rfl

theorem hubRow_map_armVal (F : Formula n) (h : HubIndex F) :
    ((hubRows F).get h).map armVal =
      if hubIsTop F h then (starAt F h).2.reverse else (starAt F h).2 := by
  unfold starAt hubIsTop
  by_cases lt : h.val < (formulaPage F true).page.stars.length
  · have lt' : h.val < (railPage F true).stars.length := by
      rwa [← page_stars_length F true]
    have hstar := page_star_snd F true h.val lt lt'
    rw [hubRows_get_left F h lt, if_pos (decide_eq_true lt)]
    simp only [allStars, List.getElem_append_left lt', List.map_map, Function.comp_def, armVal,
      Sum.elim_inl, List.map_reverse, hstar]
  · have ge : (formulaPage F true).page.stars.length ≤ h.val := by omega
    have ge' : (railPage F true).stars.length ≤ h.val := by
      rw [← page_stars_length F true]; omega
    have hj : h.val - (formulaPage F true).page.stars.length < (formulaPage F false).page.stars.length := by
      have hlt := h.isLt
      simp only [hubRows, List.length_append, List.length_map] at hlt
      omega
    have hj1 : h.val - (formulaPage F true).page.stars.length < (railPage F false).stars.length := by
      rwa [← page_stars_length F false]
    have hj' : h.val - (railPage F true).stars.length < (railPage F false).stars.length := by
      rwa [← page_stars_length F true]
    have idxEq : h.val - (formulaPage F true).page.stars.length =
        h.val - (railPage F true).stars.length := by
      rw [page_stars_length F true]
    have hstar := (page_star_snd F false (h.val - (formulaPage F true).page.stars.length) hj hj1).trans
      (getElem_congr_snd hj1 hj' idxEq)
    rw [hubRows_get_right F h ge hj, if_neg (by simp [lt])]
    simp only [allStars, List.getElem_append_right ge', List.map_map, Function.comp_def, armVal,
      Sum.elim_inr, hstar]

theorem hubRow_all_topArm (F : Formula n) (h : HubIndex F) {a : ArmId F}
    (ha : a ∈ (hubRows F).get h) : topArm a = hubIsTop F h := by
  unfold hubIsTop
  by_cases lt : h.val < (formulaPage F true).page.stars.length
  · rw [hubRows_get_left F h lt] at ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    simp [topArm, lt]
  · have ge : (formulaPage F true).page.stars.length ≤ h.val := by omega
    have hj : h.val - (formulaPage F true).page.stars.length < (formulaPage F false).page.stars.length := by
      have hlt := h.isLt
      simp only [hubRows, List.length_append, List.length_map] at hlt
      omega
    rw [hubRows_get_right F h ge hj] at ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    simp [topArm, lt]

/-! ### Explicit bijection between `HubIndex F` and `OpIndex F` -/

theorem allStars_hubs_perm (F : Formula n) :
    ((allStars F).map Prod.fst).Perm ((hubProgram F).map ScheduledHub.hub) := by
  have h := (hub_census F).map Prod.fst
  simpa [allStars, ScheduledHub.info, List.map_map, Function.comp_def] using h

theorem allStars_hubs_nodup (F : Formula n) : ((allStars F).map Prod.fst).Nodup :=
  (allStars_hubs_perm F).symm.nodup (hub_ids_unique F)

/-- Explicit forward map from geometric hub index to operation index in `routedProgram F`. -/
def hubToOp (F : Formula n) (h : HubIndex F) : OpIndex F :=
  ⟨((hubProgram F).map ScheduledHub.hub).idxOf (starAt F h).1, by
    have mem : (starAt F h).1 ∈ (hubProgram F).map ScheduledHub.hub :=
      (allStars_hubs_perm F).mem_iff.mp
        (List.mem_map.mpr ⟨starAt F h, List.getElem_mem _, rfl⟩)
    have lt := List.idxOf_lt_length mem
    simpa [hubProgram_length F] using lt⟩

/-- Explicit inverse map from operation index in `routedProgram F` to geometric hub index. -/
def opToHub (F : Formula n) (k : OpIndex F) : HubIndex F :=
  ⟨((allStars F).map Prod.fst).idxOf (scheduledAt F k).hub, by
    have mem : (scheduledAt F k).hub ∈ (allStars F).map Prod.fst :=
      (allStars_hubs_perm F).mem_iff.mpr
        (List.mem_map.mpr ⟨scheduledAt F k, scheduledAt_mem F k, rfl⟩)
    have lt := List.idxOf_lt_length mem
    simpa [hubRows_length F] using lt⟩

theorem hubToOp_hub (F : Formula n) (h : HubIndex F) :
    (scheduledAt F (hubToOp F h)).hub = (starAt F h).1 := by
  have mem : (starAt F h).1 ∈ (hubProgram F).map ScheduledHub.hub :=
    (allStars_hubs_perm F).mem_iff.mp
      (List.mem_map.mpr ⟨starAt F h, List.getElem_mem _, rfl⟩)
  have hit := getElem_idxOf_of_mem mem
  simpa only [List.getElem_map, hubToOp, scheduledAt] using hit

theorem opToHub_hub (F : Formula n) (k : OpIndex F) :
    (starAt F (opToHub F k)).1 = (scheduledAt F k).hub := by
  have mem : (scheduledAt F k).hub ∈ (allStars F).map Prod.fst :=
    (allStars_hubs_perm F).mem_iff.mpr
      (List.mem_map.mpr ⟨scheduledAt F k, scheduledAt_mem F k, rfl⟩)
  have hit := getElem_idxOf_of_mem mem
  simpa only [List.getElem_map, opToHub, starAt] using hit

theorem opToHub_hubToOp (F : Formula n) (h : HubIndex F) :
    opToHub F (hubToOp F h) = h := by
  apply Fin.ext
  change ((allStars F).map Prod.fst).idxOf (scheduledAt F (hubToOp F h)).hub = h.val
  rw [hubToOp_hub]
  have hlt : h.val < ((allStars F).map Prod.fst).length := by
    rw [List.length_map, ← hubRows_length F]
    exact h.isLt
  have eq : ((allStars F).map Prod.fst)[h.val] = (starAt F h).1 := by
    simp only [List.getElem_map, starAt]
  rw [← eq]
  exact idxOf_getElem_of_nodup (allStars_hubs_nodup F) h.val hlt

theorem hubToOp_opToHub (F : Formula n) (k : OpIndex F) :
    hubToOp F (opToHub F k) = k := by
  apply Fin.ext
  change ((hubProgram F).map ScheduledHub.hub).idxOf (starAt F (opToHub F k)).1 = k.val
  rw [opToHub_hub]
  have hlt : k.val < ((hubProgram F).map ScheduledHub.hub).length := by
    rw [List.length_map, hubProgram_length F]
    exact k.isLt
  have eq : ((hubProgram F).map ScheduledHub.hub)[k.val] = (scheduledAt F k).hub := by
    simp only [List.getElem_map, scheduledAt]
  rw [← eq]
  exact idxOf_getElem_of_nodup (hub_ids_unique F) k.val hlt

/-- Bundled explicit bijection between `HubIndex F` and `OpIndex F`. -/
structure HubBijection (F : Formula n) where
  toOp : HubIndex F → OpIndex F
  toHub : OpIndex F → HubIndex F
  left_inv : ∀ h, toHub (toOp h) = h
  right_inv : ∀ k, toOp (toHub k) = k

def hubBijection (F : Formula n) : HubBijection F where
  toOp := hubToOp F
  toHub := opToHub F
  left_inv := opToHub_hubToOp F
  right_inv := hubToOp_opToHub F

theorem hubToOp_injective (F : Formula n) {h₁ h₂ : HubIndex F}
    (eq : hubToOp F h₁ = hubToOp F h₂) : h₁ = h₂ := by
  simpa only [opToHub_hubToOp] using congrArg (opToHub F) eq

theorem hubToOp_surjective (F : Formula n) (k : OpIndex F) :
    ∃ h : HubIndex F, hubToOp F h = k :=
  ⟨opToHub F k, hubToOp_opToHub F k⟩

theorem opToHub_injective (F : Formula n) {k₁ k₂ : OpIndex F}
    (eq : opToHub F k₁ = opToHub F k₂) : k₁ = k₂ := by
  simpa only [hubToOp_opToHub] using congrArg (hubToOp F) eq

theorem opToHub_surjective (F : Formula n) (h : HubIndex F) :
    ∃ k : OpIndex F, opToHub F k = h :=
  ⟨hubToOp F h, opToHub_hubToOp F h⟩

theorem scheduled_unique_of_hub (F : Formula n) {s₁ s₂ : ScheduledHub F}
    (h₁ : s₁ ∈ hubProgram F) (h₂ : s₂ ∈ hubProgram F) (eq : s₁.hub = s₂.hub) : s₁ = s₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  have same : i = j :=
    eq_of_nodup_getElem (hub_ids_unique F)
      (by rw [List.length_map]; exact hi)
      (by rw [List.length_map]; exact hj)
      (by simp only [List.getElem_map]; exact eq)
  subst same
  rfl

theorem hubToOp_unique_hub (F : Formula n) (h : HubIndex F) (k : OpIndex F) :
    (scheduledAt F k).hub = (starAt F h).1 ↔ k = hubToOp F h := by
  constructor
  · intro eq
    apply Fin.ext
    have hk : k.val < ((hubProgram F).map ScheduledHub.hub).length := by
      rw [List.length_map, hubProgram_length F]; exact k.isLt
    have hm : (hubToOp F h).val < ((hubProgram F).map ScheduledHub.hub).length := by
      rw [List.length_map, hubProgram_length F]; exact (hubToOp F h).isLt
    exact eq_of_nodup_getElem (hub_ids_unique F) hk hm
      (by
        simp only [List.getElem_map]
        exact eq.trans (hubToOp_hub F h).symm)
  · rintro rfl
    exact hubToOp_hub F h

/-! ### Exact matching of `info`, `top`, `boundary`, and `hubRows` -/

theorem hub_match_info_and_top (F : Formula n) (h : HubIndex F) :
    (scheduledAt F (hubToOp F h)).info = starAt F h ∧
    (scheduledAt F (hubToOp F h)).top = hubIsTop F h := by
  obtain ⟨s, hs, hinfo, htop⟩ := (hub_on_page F (hubIsTop F h) (starAt F h)).mp (starAt_mem_page F h)
  have hhub : s.hub = (scheduledAt F (hubToOp F h)).hub := by
    calc s.hub = (starAt F h).1 := congrArg Prod.fst hinfo
      _ = (scheduledAt F (hubToOp F h)).hub := (hubToOp_hub F h).symm
  have heq : s = scheduledAt F (hubToOp F h) :=
    scheduled_unique_of_hub F hs (scheduledAt_mem F (hubToOp F h)) hhub
  subst heq
  exact ⟨hinfo, htop⟩

theorem hub_match_info (F : Formula n) (h : HubIndex F) :
    (scheduledAt F (hubToOp F h)).info = starAt F h :=
  (hub_match_info_and_top F h).1

theorem hub_match_arms (F : Formula n) (h : HubIndex F) :
    (scheduledAt F (hubToOp F h)).arms = (starAt F h).2 :=
  congrArg Prod.snd (hub_match_info F h)

theorem hub_match_top (F : Formula n) (h : HubIndex F) :
    (scheduledAt F (hubToOp F h)).top = hubIsTop F h :=
  (hub_match_info_and_top F h).2

/-- Exact ordered equality of boundary `Arm F` labels at hub `h`. -/
theorem hub_match_boundary_vals (F : Formula n) (h : HubIndex F) :
    ((hubRows F).get h).map armVal = (scheduledAt F (hubToOp F h)).boundary := by
  rw [hubRow_map_armVal F h, ScheduledHub.boundary, hub_match_top F h, hub_match_arms F h]

/-- Exact ordered equality of the actual `ArmId F` row at hub `h`. -/
theorem hub_match_boundary_armIds (F : Formula n) (h : HubIndex F) :
    (hubRows F).get h = (scheduledAt F (hubToOp F h)).boundary.map armId := by
  have hmap := congrArg (List.map (armId (F := F))) (hub_match_boundary_vals F h)
  simpa [List.map_map, Function.comp_def, armId_armVal] using hmap

theorem hub_head_topArm (F : Formula n) (h : HubIndex F) :
    (((hubRows F).get h).head?.map (topArm (F := F))).getD false = hubIsTop F h := by
  have hne : (scheduledAt F (hubToOp F h)).arms ≠ [] :=
    (hub_arms (scheduledAt_mem F (hubToOp F h))).1
  have hneB : (scheduledAt F (hubToOp F h)).boundary ≠ [] := by
    unfold ScheduledHub.boundary
    split <;> simpa using hne
  have hneRow : (hubRows F).get h ≠ [] := by
    rw [hub_match_boundary_armIds F h]
    simpa using hneB
  obtain ⟨a, as, eq⟩ := List.exists_cons_of_ne_nil hneRow
  have hmem : a ∈ (hubRows F).get h := eq ▸ List.mem_cons_self
  rw [eq]
  simpa using hubRow_all_topArm F h hmem

theorem hub_head_topArm_eq_top (F : Formula n) (h : HubIndex F) :
    (((hubRows F).get h).head?.map (topArm (F := F))).getD false =
      (scheduledAt F (hubToOp F h)).top :=
  (hub_head_topArm F h).trans (hub_match_top F h).symm

/-! ### Uniqueness by shared arm / boundary list -/

theorem hubProgram_arms_nodup (F : Formula n) :
    ((hubProgram F).flatMap ScheduledHub.arms).Nodup := by
  have hperm1 : ((allStars F).flatMap Prod.snd).Perm
      ((hubProgram F).flatMap ScheduledHub.arms) := by
    have p := (hub_census F).flatMap_right Prod.snd
    simpa [allStars, ScheduledHub.info, List.flatMap_map, Function.comp_def] using p
  have hperm2 : ((allStars F).flatMap Prod.snd).Perm
      ((railPage F true).word ++ (railPage F false).word) := by
    simp only [allStars, List.flatMap_append]
    exact (railPage F true).star_sites.append (railPage F false).star_sites
  have hnd : ((railPage F true).word ++ (railPage F false).word).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨rail_page_unique F true, rail_page_unique F false, ?_⟩
    intro a ha b hb eq
    subst eq
    have ht := (arm_on_page a true).mp ha
    have hf := (arm_on_page a false).mp hb
    rw [ht] at hf
    cases hf
  exact hperm1.nodup (hperm2.symm.nodup hnd)

theorem hub_arm_unique (F : Formula n) {k₁ k₂ : OpIndex F} {a : Arm F}
    (h₁ : a ∈ (scheduledAt F k₁).arms) (h₂ : a ∈ (scheduledAt F k₂).arms) : k₁ = k₂ := by
  apply Fin.ext
  have hk₁ : k₁.val < (hubProgram F).length := by rw [hubProgram_length F]; exact k₁.isLt
  have hk₂ : k₂.val < (hubProgram F).length := by rw [hubProgram_length F]; exact k₂.isLt
  exact nodup_flatMap_disjoint (hubProgram_arms_nodup F) hk₁ hk₂ h₁ h₂

private theorem mem_arms_of_mem_boundary {F : Formula n} {s : ScheduledHub F} {a : Arm F}
    (ha : a ∈ s.boundary) : a ∈ s.arms := by
  unfold ScheduledHub.boundary at ha
  split at ha
  · exact List.mem_reverse.mp ha
  · exact ha

theorem hubToOp_unique_shared_arm (F : Formula n) (h : HubIndex F) (k : OpIndex F) {a : Arm F}
    (h₁ : a ∈ (scheduledAt F k).boundary) (h₂ : a ∈ ((hubRows F).get h).map armVal) :
    k = hubToOp F h := by
  rw [hub_match_boundary_vals F h] at h₂
  exact hub_arm_unique F (mem_arms_of_mem_boundary h₁) (mem_arms_of_mem_boundary h₂)

theorem hubToOp_unique_info (F : Formula n) (h : HubIndex F) (k : OpIndex F) :
    (scheduledAt F k).info = starAt F h ↔ k = hubToOp F h := by
  constructor
  · intro eq
    exact (hubToOp_unique_hub F h k).mp (congrArg Prod.fst eq)
  · rintro rfl
    exact hub_match_info F h

theorem hubToOp_unique_boundary (F : Formula n) (h : HubIndex F) (k : OpIndex F) :
    (scheduledAt F k).boundary = ((hubRows F).get h).map armVal ↔ k = hubToOp F h := by
  constructor
  · intro eq
    have hne : (scheduledAt F k).arms ≠ [] := (hub_arms (scheduledAt_mem F k)).1
    have hneB : (scheduledAt F k).boundary ≠ [] := by
      unfold ScheduledHub.boundary
      split <;> simpa using hne
    obtain ⟨a, as, hcons⟩ := List.exists_cons_of_ne_nil hneB
    have ha1 : a ∈ (scheduledAt F k).boundary := hcons ▸ List.mem_cons_self
    have ha2 : a ∈ ((hubRows F).get h).map armVal := eq ▸ ha1
    exact hubToOp_unique_shared_arm F h k ha1 ha2
  · rintro rfl
    exact (hub_match_boundary_vals F h).symm

theorem hubToOp_unique_row (F : Formula n) (h : HubIndex F) (k : OpIndex F) :
    (scheduledAt F k).boundary.map armId = (hubRows F).get h ↔ k = hubToOp F h := by
  constructor
  · intro eq
    have hval := congrArg (List.map (armVal (F := F))) eq
    simp only [List.map_map, Function.comp_def, armVal_armId, List.map_id'] at hval
    exact (hubToOp_unique_boundary F h k).mp hval
  · rintro rfl
    exact (hub_match_boundary_armIds F h).symm

/-! ### Crossing / single kind matching -/

/-- Whether a `SlotGraph.Patch` is a crossing (4-arm / 8-port) operation. -/
def isCrossingOp : SlotGraph.Patch V → Bool
  | .single _ => false
  | .crossing _ _ => true

theorem scheduled_arms_length {F : Formula n} {s : ScheduledHub F} (hs : s ∈ hubProgram F) :
    s.arms.length = if isCrossingOp s.op then 4 else 2 := by
  simp only [hubProgram, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton,
    bySlab] at hs
  rcases hs with ((⟨j, _, p, _, rfl⟩ | ⟨o, _, rfl⟩) | ⟨x, _, rfl⟩) | rfl
  · cases p with
    | one o => simp [slabHub, packetArms, Packet.op, isCrossingOp]
    | pair a b =>
      by_cases odd : j.val % 2 = 1 <;> simp [slabHub, packetArms, Packet.op, isCrossingOp, odd]
  · simp [fanHub, isCrossingOp]
  · simp [varHub, isCrossingOp]
  · simp [spareHub, isCrossingOp]

theorem hub_length_eq_op_kind (F : Formula n) (h : HubIndex F) :
    ((hubRows F).get h).length = if isCrossingOp (routedOp F (hubToOp F h)) then 4 else 2 := by
  have h1 : ((hubRows F).get h).length = (scheduledAt F (hubToOp F h)).boundary.length := by
    simpa using congrArg List.length (hub_match_boundary_vals F h)
  have h2 : (scheduledAt F (hubToOp F h)).boundary.length =
      (scheduledAt F (hubToOp F h)).arms.length := by
    unfold ScheduledHub.boundary
    split <;> simp
  rw [h1, h2, scheduled_arms_length (scheduledAt_mem F (hubToOp F h)), scheduledAt_op]

theorem hub_is_crossing_iff (F : Formula n) (h : HubIndex F) :
    ((hubRows F).get h).length = 4 ↔ ∃ a b, routedOp F (hubToOp F h) = .crossing a b := by
  rw [hub_length_eq_op_kind F h]
  cases routedOp F (hubToOp F h) with
  | single a => simp [isCrossingOp]
  | crossing a b => simp [isCrossingOp]

theorem hub_is_single_iff (F : Formula n) (h : HubIndex F) :
    ((hubRows F).get h).length = 2 ↔ ∃ a, routedOp F (hubToOp F h) = .single a := by
  rw [hub_length_eq_op_kind F h]
  cases routedOp F (hubToOp F h) with
  | single a => simp [isCrossingOp]
  | crossing a b => simp [isCrossingOp]

theorem hubRing_length (F : Formula n) (p : Spokes (RealDart F) (ArmId F)) (h : HubIndex F) :
    (hubRing F p h).length = if isCrossingOp (routedOp F (hubToOp F h)) then 8 else 4 := by
  have hd : (hubRing F p h).length = 2 * ((hubRows F).get h).length := by
    simp [hubRing, Spokes.doubled, List.length_flatMap, List.map_const', Nat.mul_comm]
  rw [hd, hub_length_eq_op_kind F h]
  cases isCrossingOp (routedOp F (hubToOp F h)) <;> rfl

/-! ### Doubled-port lists before and after binding (reflection & 2-position rotation) -/

/-- The abstract doubled-port sequence of a hub row before binding: for each arm `a`,
`false` denotes its first surviving stub (`p.first a`) and `true` denotes its second
surviving stub (`p.last a`). -/
def doubledPorts (xs : List P) : List (P × Bool) :=
  xs.flatMap (fun a => [(a, false), (a, true)])

/-- Evaluate an abstract doubled-port `(a, second)` to its actual `RealDart F`
under a spoke contraction `p`. -/
def spokeStub (p : Spokes D P) : P × Bool → D
  | (a, false) => p.first a
  | (a, true) => p.last a

theorem spokes_doubled_eq_map (p : Spokes D P) (xs : List P) :
    p.doubled xs = (doubledPorts xs).map (spokeStub p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Spokes.doubled, doubledPorts, List.flatMap_cons, List.map_append,
      List.map_cons, List.map_nil, spokeStub] at ih ⊢
    exact congrArg (fun t => p.first x :: p.last x :: t) ih

/-- Directed slot-endpoint tag `(Tag (Name F) × Bool)` carried by each abstract
doubled-port `(a, second)` before binding.
- On upper rails (`topArm a = true`), the clockwise polygon traverses the slot
  forward, so `first` is the destination end (`true`) and `last` is the source
  end (`false`).
- On lower rails (`topArm a = false`), the clockwise polygon traverses the slot
  backward, so `first` is the source end (`false`) and `last` is the destination
  end (`true`). -/
def stubTag {F : Formula n} : ArmId F × Bool → Tag (Name F) × Bool
  | (a, false) => ((armVal a).tag, topArm a)
  | (a, true) => ((armVal a).tag, !(topArm a))

/-- The exact boundary-port reordering that `installHub` applies before binding
the numbered disk template:
- reflection (`xs.reverse`) on upper hubs,
- two-port rotation (`xs.drop 2 ++ xs.take 2`) on lower crossings,
- identity (`xs`) on lower single hubs. -/
def hubBindOrder {F : Formula n} (h : HubIndex F) (xs : List α) : List α :=
  let arms := (hubRows F).get h
  if arms.length = 4 then
    if (arms.head?.map (topArm (F := F))).getD false then xs.reverse
    else xs.drop 2 ++ xs.take 2
  else
    if (arms.head?.map (topArm (F := F))).getD false then xs.reverse
    else xs

theorem hubBindOrder_map {F : Formula n} (h : HubIndex F) (f : α → β) (xs : List α) :
    hubBindOrder h (xs.map f) = (hubBindOrder h xs).map f := by
  unfold hubBindOrder
  dsimp only
  split <;> split <;> simp [List.map_reverse, List.map_append, List.map_drop, List.map_take]

theorem hubBindOrder_length {F : Formula n} (h : HubIndex F) (xs : List α) :
    (hubBindOrder h xs).length = xs.length := by
  unfold hubBindOrder
  dsimp only
  split <;> split
  · simp
  · simpa using (List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop 2 xs))).length_eq
  · simp
  · rfl

theorem hubBindOrder_eq_cases (F : Formula n) (h : HubIndex F) (xs : List α) :
    hubBindOrder h xs =
      if hubIsTop F h then xs.reverse
      else if isCrossingOp (routedOp F (hubToOp F h)) then xs.drop 2 ++ xs.take 2
      else xs := by
  unfold hubBindOrder
  dsimp only
  rw [hub_length_eq_op_kind F h, hub_head_topArm F h]
  cases isCrossingOp (routedOp F (hubToOp F h)) <;> cases hubIsTop F h <;> simp

theorem hub_doubledPorts_eq (F : Formula n) (h : HubIndex F) :
    doubledPorts ((hubRows F).get h) =
      (scheduledAt F (hubToOp F h)).boundary.flatMap (fun a => [(armId a, false), (armId a, true)]) := by
  rw [hub_match_boundary_armIds F h, doubledPorts, List.flatMap_map]

/-- Before binding, the doubled-port tag sequence at hub `h` equals `rawTags`
of the uniquely matched `ScheduledHub`. -/
theorem hub_doubledPorts_tags (F : Formula n) (h : HubIndex F) :
    (doubledPorts ((hubRows F).get h)).map stubTag = rawTags (scheduledAt F (hubToOp F h)) := by
  rw [hub_doubledPorts_eq F h, rawTags, List.map_flatMap]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro a ha
  have htop : a.top = (scheduledAt F (hubToOp F h)).top :=
    (hub_arms (scheduledAt_mem F (hubToOp F h))).2 a (mem_arms_of_mem_boundary ha)
  cases ht : (scheduledAt F (hubToOp F h)).top
  · simp [stubTag, armVal_armId, topArm_armId, htop, ht]
  · simp [stubTag, armVal_armId, topArm_armId, htop, ht]

theorem hubBindOrder_rawTags_eq_numericTags (F : Formula n) (h : HubIndex F) :
    hubBindOrder h (rawTags (scheduledAt F (hubToOp F h))) =
      numericTags (scheduledAt F (hubToOp F h)) := by
  rw [hubBindOrder_eq_cases F h, ← hub_match_top F h, ← scheduledAt_op F (hubToOp F h)]
  unfold numericTags
  cases (scheduledAt F (hubToOp F h)).top
  · cases (scheduledAt F (hubToOp F h)).op <;> simp [isCrossingOp]
  · simp

/-- Exact equality between the bound doubled-port tag list at geometric hub `h`
and `portTags` of the uniquely matched operation in `routedProgram F`. -/
theorem hub_bound_portTags (F : Formula n) (h : HubIndex F) :
    (hubBindOrder h (doubledPorts ((hubRows F).get h))).map stubTag =
      portTags (routedOp F (hubToOp F h)) := by
  rw [← hubBindOrder_map, hub_doubledPorts_tags F h, hubBindOrder_rawTags_eq_numericTags F h,
    template_ports (scheduledAt_mem F (hubToOp F h)), scheduledAt_op]

/-- Explicit case split of the doubled-port tag list before binding, showing
exact agreement with `portTags (routedOp F (hubToOp F h))` up to reflection on
upper hubs and the two-position rotation on lower crossings. -/
theorem hub_doubled_portTags_cases (F : Formula n) (h : HubIndex F) :
    let raw := (doubledPorts ((hubRows F).get h)).map stubTag
    (hubIsTop F h = true → raw.reverse = portTags (routedOp F (hubToOp F h))) ∧
    (hubIsTop F h = false → isCrossingOp (routedOp F (hubToOp F h)) = false →
      raw = portTags (routedOp F (hubToOp F h))) ∧
    (hubIsTop F h = false → isCrossingOp (routedOp F (hubToOp F h)) = true →
      raw.drop 2 ++ raw.take 2 = portTags (routedOp F (hubToOp F h))) := by
  have main := hub_bound_portTags F h
  rw [← hubBindOrder_map, hubBindOrder_eq_cases F h] at main
  refine ⟨fun ht => by simp only [ht, if_true] at main; exact main,
          fun hf hs => by simp only [hf, hs, Bool.false_eq_true, if_false] at main; exact main,
          fun hf hc => by simp only [hf, hc, Bool.false_eq_true, if_false, if_true] at main; exact main⟩

/-! ### Exact arm-level and `RealDart`-level slot correspondence -/

/-- The ordered list of slot tags attached to a `SlotGraph.Patch` (length 2 for
`.single`, length 4 for `.crossing`, matching `portTags`). -/
def opSlots : SlotGraph.Patch V → List (Tag V)
  | .single (a, b) => [a, b]
  | .crossing (a, b) (c, d) => [a, d, b, c]

theorem portTags_eq_opSlots (op : SlotGraph.Patch V) :
    portTags op = (opSlots op).flatMap (fun t => [(t, false), (t, true)]) := by
  cases op with
  | single p => rcases p with ⟨a, b⟩; rfl
  | crossing p q => rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩; rfl

/-- The ordered arms of a `ScheduledHub` in numbered template-port order (after
reversing top boundaries and rotating lower crossings by 1 arm = 2 ports). -/
def templateArms {F : Formula n} (s : ScheduledHub F) : List (Arm F) :=
  if s.top then s.arms
  else match s.op with
    | .single _ => s.arms
    | .crossing _ _ => s.arms.drop 1 ++ s.arms.take 1

private theorem reverse_flatMap_pair (f g : α → β) (xs : List α) :
    (xs.reverse.flatMap (fun a => [f a, g a])).reverse = xs.flatMap (fun a => [g a, f a]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_append, ih]

private theorem rotate2_flatMap_pair (f g : α → β) (xs : List α) :
    (xs.flatMap (fun a => [f a, g a])).drop 2 ++ (xs.flatMap (fun a => [f a, g a])).take 2 =
      (xs.drop 1 ++ xs.take 1).flatMap (fun a => [f a, g a]) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp [List.flatMap_append]

theorem scheduled_templateArms_tags {F : Formula n} {s : ScheduledHub F} (hs : s ∈ hubProgram F) :
    (templateArms s).map Arm.tag = opSlots s.op := by
  simp only [hubProgram, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton,
    bySlab] at hs
  rcases hs with ((⟨j, _, p, _, rfl⟩ | ⟨o, _, rfl⟩) | ⟨x, _, rfl⟩) | rfl
  · cases p <;> by_cases even : j.val % 2 = 0
    all_goals have parity : (j.val % 2 = 1) ↔ ¬ j.val % 2 = 0 := by omega
    all_goals simp [templateArms, opSlots, slabHub, packetArms, Packet.op, Arm.tag,
      even, parity, beq_eq_false_iff_ne, spanLink, Prod.swap]
  · rfl
  · rfl
  · rfl

theorem hub_templateArms_tags (F : Formula n) (h : HubIndex F) :
    (templateArms (scheduledAt F (hubToOp F h))).map Arm.tag =
      opSlots (routedOp F (hubToOp F h)) := by
  rw [← scheduledAt_op F (hubToOp F h)]
  exact scheduled_templateArms_tags (scheduledAt_mem F (hubToOp F h))

/-- The source-end and destination-end `RealDart F` stubs of an arm `a` under
spoke contraction `p`. -/
def slotSourceDart {F : Formula n} (p : Spokes (RealDart F) (ArmId F)) (a : Arm F) : RealDart F :=
  if a.top then p.last (armId a) else p.first (armId a)

def slotDestDart {F : Formula n} (p : Spokes (RealDart F) (ArmId F)) (a : Arm F) : RealDart F :=
  if a.top then p.first (armId a) else p.last (armId a)

/-- Exact `RealDart F` doubled-port list of `hubRing F p h` before binding. -/
theorem hubRing_eq_boundary (F : Formula n) (p : Spokes (RealDart F) (ArmId F)) (h : HubIndex F) :
    hubRing F p h =
      (scheduledAt F (hubToOp F h)).boundary.flatMap
        (fun a => [p.first (armId a), p.last (armId a)]) := by
  rw [hubRing, spokes_doubled_eq_map, hub_doubledPorts_eq F h, List.map_flatMap]
  rfl

private theorem bound_ring_of_scheduled (F : Formula n) (p : Spokes (RealDart F) (ArmId F))
    (s : ScheduledHub F) (hs : s ∈ hubProgram F) :
    let ring := s.boundary.flatMap (fun a => [p.first (armId a), p.last (armId a)])
    (if s.top then ring.reverse
     else if isCrossingOp s.op then ring.drop 2 ++ ring.take 2
     else ring) =
    (templateArms s).flatMap (fun a => [slotSourceDart p a, slotDestDart p a]) := by
  have hall : ∀ a ∈ s.arms, a.top = s.top := (hub_arms hs).2
  cases ht : s.top
  · have hpair : ∀ a ∈ s.arms,
        [p.first (armId a), p.last (armId a)] = [slotSourceDart p a, slotDestDart p a] := by
      intro a ha
      have haTop : a.top = false := (hall a ha).trans ht
      simp [slotSourceDart, slotDestDart, haTop]
    cases hop : s.op
    · simp only [Bool.false_eq_true, if_false, isCrossingOp, ScheduledHub.boundary, ht,
        templateArms, hop]
      exact flatMap_congr hpair
    · simp only [Bool.false_eq_true, if_false, isCrossingOp, if_true, ScheduledHub.boundary, ht,
        templateArms, hop]
      rw [rotate2_flatMap_pair]
      apply flatMap_congr
      intro a ha
      have ha' : a ∈ s.arms := by
        have hp : (s.arms.drop 1 ++ s.arms.take 1).Perm s.arms :=
          List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop 1 s.arms))
        exact hp.mem_iff.mp ha
      exact hpair a ha'
  · simp only [if_true, ScheduledHub.boundary, ht, templateArms]
    rw [reverse_flatMap_pair]
    apply flatMap_congr
    intro a ha
    have haTop : a.top = true := (hall a ha).trans ht
    simp [slotSourceDart, slotDestDart, haTop]

/-- Exact `RealDart F` doubled-port list after applying `hubBindOrder h`
(reflection on upper hubs, 2-position rotation on lower crossings): it pairs
every arm in `templateArms` (whose `.map Arm.tag` equals `opSlots`) with its
`[slotSourceDart, slotDestDart]` pair. -/
theorem hubBindOrder_hubRing_eq_slots (F : Formula n) (p : Spokes (RealDart F) (ArmId F))
    (h : HubIndex F) :
    hubBindOrder h (hubRing F p h) =
      (templateArms (scheduledAt F (hubToOp F h))).flatMap
        (fun a => [slotSourceDart p a, slotDestDart p a]) := by
  rw [hubBindOrder_eq_cases F h, ← hub_match_top F h, ← scheduledAt_op F (hubToOp F h),
    hubRing_eq_boundary F p h]
  exact bound_ring_of_scheduled F p (scheduledAt F (hubToOp F h)) (scheduledAt_mem F (hubToOp F h))

/-- Case-split form of `hubBindOrder_hubRing_eq_slots` directly on `hubRing F p h`. -/
theorem hubRing_cases (F : Formula n) (p : Spokes (RealDart F) (ArmId F)) (h : HubIndex F) :
    let ring := hubRing F p h
    let bound := (templateArms (scheduledAt F (hubToOp F h))).flatMap
      (fun a => [slotSourceDart p a, slotDestDart p a])
    (hubIsTop F h = true → ring.reverse = bound) ∧
    (hubIsTop F h = false → isCrossingOp (routedOp F (hubToOp F h)) = false → ring = bound) ∧
    (hubIsTop F h = false → isCrossingOp (routedOp F (hubToOp F h)) = true →
      ring.drop 2 ++ ring.take 2 = bound) := by
  have main := hubBindOrder_hubRing_eq_slots F p h
  rw [hubBindOrder_eq_cases F h] at main
  refine ⟨fun ht => by simp only [ht, if_true] at main; exact main,
          fun hf hs => by simp only [hf, hs, Bool.false_eq_true, if_false] at main; exact main,
          fun hf hc => by simp only [hf, hc, Bool.false_eq_true, if_false, if_true] at main; exact main⟩

/-! ### Exact template placement of `installHub` and `hubPiece` -/

/-- Identify the numbered internal darts and bound boundary port list of an
installed hub disk (`installHub` / `hubPiece`). -/
structure HubPlacement {D J K : Type} {xs : List D} (bound : List D)
    (t : Patch (Fin k) J K) (p : NamedDisk D xs) where
  width : bound.length = k
  seg : J → p.J
  unseg : p.J → J
  left : ∀ j, unseg (seg j) = j
  right : ∀ u, seg (unseg u) = u
  mates : ∀ j, p.patch.mate (seg j) = seg (t.mate j)
  rows : p.patch.rows = t.rows.map (List.map (Sum.elim
    (fun i : Fin k => Sum.inl (bound.get (i.cast width.symm))) (fun j => Sum.inr (seg j))))

private def place_bindPorts [DecidableEq D] [DecidableEq J] [DecidableEq K] (xs : List D)
    (nd : xs.Nodup) (width : xs.length = k) (t : Patch (Fin k) J K)
    (h : Fills t (List.finRange k)) :
    HubPlacement xs t (bindPorts xs nd width t h) := by
  refine ⟨width, id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  apply congrArg (fun f => t.rows.map (List.map f))
  funext x
  cases x <;> rfl

private def place_bindMirror [DecidableEq D] [DecidableEq J] [DecidableEq K] (xs : List D)
    (nd : xs.Nodup) (width : xs.length = k + 1) (t : Patch (Fin (k + 1)) J K)
    (h : Fills t (List.finRange (k + 1))) (back : ∀ i, t.back (.inl i) = .inl (spineNext i)) :
    HubPlacement xs.reverse t.mirror (bindMirror xs nd width t h back) := by
  refine ⟨by simpa using width, id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  apply congrArg (fun f => t.mirror.rows.map (List.map f))
  funext x
  cases x <;> rfl

private def place_bindBottomCross [DecidableEq D] (xs : List D) (nd : xs.Nodup)
    (width : xs.length = 8) :
    HubPlacement (xs.drop 2 ++ xs.take 2) crossDisk.patch (bindBottomCross xs nd width) := by
  unfold bindBottomCross
  dsimp only
  have perm : (xs.drop 2 ++ xs.take 2).Perm xs :=
    List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop 2 xs))
  let p := place_bindPorts (xs.drop 2 ++ xs.take 2) (perm.symm.nodup nd)
    (perm.length_eq.trans width) crossDisk.patch cross_disk_fills
  exact ⟨p.width, p.seg, p.unseg, p.left, p.right, p.mates, p.rows⟩

/-- Exact placement of a crossing hub disk installed by `installHub`, showing it
binds `crossDisk.patch` (mirrored on upper hubs) directly to `hubBindOrder h (hubRing F p h)`. -/
def installHubCrossPlacement (F : Formula n) (p : Spokes (RealDart F) (ArmId F))
    (h : HubIndex F) (nd : (hubRing F p h).Nodup)
    (hc : isCrossingOp (routedOp F (hubToOp F h)) = true) :
    HubPlacement (hubBindOrder h (hubRing F p h))
      (if hubIsTop F h then crossDisk.patch.mirror else crossDisk.patch)
      (installHub F p h nd) := by
  have hlen : ((hubRows F).get h).length = 4 := by
    rw [hub_length_eq_op_kind F h, hc]; rfl
  have hring : (hubRing F p h).length = 8 := by
    rw [hubRing_length F p h, hc]; rfl
  have htop := hub_head_topArm F h
  unfold installHub hubBindOrder
  dsimp only
  split
  · rw [htop]
    cases hubIsTop F h
    · simp only [Bool.false_eq_true, if_false]
      exact place_bindBottomCross (p.doubled ((hubRows F).get h)) nd hring
    · simp only [if_true]
      exact place_bindMirror (k := 7) (p.doubled ((hubRows F).get h)) nd hring
        crossDisk.patch cross_disk_fills (by decide)
  · rename_i hne
    exact False.elim (hne hlen)

/-- Exact placement of a single-XOR hub disk installed by `installHub`, showing it
binds `singleDisk.patch` (mirrored on upper hubs) directly to `hubBindOrder h (hubRing F p h)`. -/
def installHubSinglePlacement (F : Formula n) (p : Spokes (RealDart F) (ArmId F))
    (h : HubIndex F) (nd : (hubRing F p h).Nodup)
    (hs : isCrossingOp (routedOp F (hubToOp F h)) = false) :
    HubPlacement (hubBindOrder h (hubRing F p h))
      (if hubIsTop F h then singleDisk.patch.mirror else singleDisk.patch)
      (installHub F p h nd) := by
  have hlen : ((hubRows F).get h).length ≠ 4 := by
    rw [hub_length_eq_op_kind F h, hs]; decide
  have hring : (hubRing F p h).length = 4 := by
    rw [hubRing_length F p h, hs]; rfl
  have htop := hub_head_topArm F h
  unfold installHub hubBindOrder
  dsimp only
  split
  · rename_i heq
    exact False.elim (hlen heq)
  · rw [htop]
    cases hubIsTop F h
    · simp only [Bool.false_eq_true, if_false]
      exact place_bindPorts (p.doubled ((hubRows F).get h)) nd hring
        singleDisk.patch single_disk_fills
    · simp only [if_true]
      exact place_bindMirror (k := 3) (p.doubled ((hubRows F).get h)) nd hring
        singleDisk.patch single_disk_fills (by decide)

/-- Specialization of `installHubCrossPlacement` to `hubPiece s h`. -/
def crossHubPlacement {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (hc : isCrossingOp (routedOp F (hubToOp F h)) = true) :
    HubPlacement (hubBindOrder h (hubRing F s.spokes h))
      (if hubIsTop F h then crossDisk.patch.mirror else crossDisk.patch)
      (hubPiece s h) :=
  installHubCrossPlacement F s.spokes h (hub_no_duplicate s h) hc

/-- Specialization of `installHubSinglePlacement` to `hubPiece s h`. -/
def singleHubPlacement {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (hs : isCrossingOp (routedOp F (hubToOp F h)) = false) :
    HubPlacement (hubBindOrder h (hubRing F s.spokes h))
      (if hubIsTop F h then singleDisk.patch.mirror else singleDisk.patch)
      (hubPiece s h) :=
  installHubSinglePlacement F s.spokes h (hub_no_duplicate s h) hs

end DiceReduction.Plesnik.Layout
