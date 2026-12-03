import DiceReduction.FormulaLayoutOrdinals

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation PortGraphs SlotGraph FormulaLayoutBit

attribute [local irreducible] routedProgram railInternal formulaSpokes hubProgram railSlot relayNames
set_option maxHeartbeats 4000000

abbrev layoutRecords (F : Formula n) := (hubProgram F).map (hubRecord F)

private theorem denseSource_inj {F : Formula n} {a b : Name F} (h : denseSource F a=denseSource F b) : a=b := by
  let num := Numbering.baseNumbering F.length (relayNames F).length n
  have e : num.encode (Base.vertex a)=num.encode (Base.vertex b) := Fin.ext h
  exact Base.vertex_inj (by simpa only [num.left] using congrArg num.decode e)

private theorem scheduled_arm_top {F : Formula n} {s : ScheduledHub F} (hs : s∈hubProgram F)
    {a : Arm F} (ha : a∈routedTemplateArms s) : a.top=s.top := by
  replace ha := (routedTemplateArms_perm_arms s).mem_iff.mp ha
  simp only [hubProgram,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_singleton,bySlab] at hs
  rcases hs with ((⟨j,_,p,_,rfl⟩|⟨o,_,rfl⟩)|⟨x,_,rfl⟩)|rfl
  · cases p <;> by_cases t : j.val%2=1 <;> simp [slabHub,packetArms,t] at ha <;>
      rcases ha with h|h <;> first | subst a; rfl | rcases h with h|h <;> first | subst a; rfl | rcases h with h|h <;> subst a <;> rfl
  all_goals simp only [fanHub,varHub,spareHub,List.mem_cons,List.not_mem_nil,or_false] at ha
  all_goals rcases ha with rfl|rfl <;> rfl

private theorem railSlot_flip (F : Formula n) (r : Rail F) (o : ∀ c,r≠.clause c) (top : Bool) :
    railSlot F (!top) r o = ((railSlot F top r o).1,!(railSlot F top r o).2) := by
  cases r with
  | clause c => exact (o c rfl).elim
  | relay j a => cases top <;> cases h : (j.val%2==0) <;> simp [railSlot,active,h]
  | _ => cases top <;> simp [railSlot]

private theorem arm_tag_side {F : Formula n} (r : Rail F) (ord : ∀ c,r≠.clause c) (top : Bool)
    (a : Arm F) (h : a.tag=railSlot F top r ord) : a.top=top := by
  have hit : armHit F a∈routedHits F (railSlot F top r ord) := (routedHits_mem_iff ..).mpr
    (by rw [←hitArm_tag, hitArm_armHit,h])
  have x := List.mem_map_of_mem (f:=hitArm F) (List.mem_reverse.mpr hit)
  rw [routedHits_railSlot_arms F top r ord,hitArm_armHit] at x
  exact (station_owns r top a x).2

private theorem arm_matches_slot {F : Formula n} (r : Rail F) (ord : ∀ c,r≠.clause c) (top : Bool)
    (a : Arm F) : a.top=top ∧ denseSource F a.tag.1=denseSource F (railSlot F top r ord).1 ↔
      a.tag=railSlot F top r ord := by
  let t := railSlot F top r ord
  constructor
  · rintro ⟨page,origin⟩
    have same : a.tag.1=t.1 := denseSource_inj origin
    by_cases bit : a.tag.2=t.2
    · exact Prod.ext same bit
    have opp : a.tag.2= !t.2 := (by decide : ∀ x y : Bool,x≠y → x= !y) _ _ bit
    have other := arm_tag_side r ord (!top) a (by rw [railSlot_flip]; exact Prod.ext same opp)
    cases top <;> simp_all
  · intro ht
    exact ⟨arm_tag_side r ord top a ht,by rw [ht]⟩

theorem opSlots_map (f : V→W) (p : Patch V) :
    opSlots (p.map f)=(opSlots p).map (fun t => (f t.1,t.2)) := by
  cases p <;> rfl

theorem hitArm_page (F : Formula n) (h : SlotHit (routedProgram F)) :
    (hitArm F h).top=(scheduledAt F h.index).top :=
  scheduled_arm_top (scheduledAtOp_mem F h.index) (hitArm_mem_templateArms F h)

private theorem count_one (F : Formula n) (k : OpIndex F) (r : Rail F) (ord : ∀ c,r≠.clause c)
    (top : Bool) :
    let s := scheduledAt F k
    let t := railSlot F top r ord
    let h := hubRecord F s
    (if h.top == top then ((opSlots h.op).filter (fun z => z.1 == denseSource F t.1)).length else 0) =
      (findMappedPort (id : Name F → Name F) ((routedProgram F).get k) t).toList.length := by
  dsimp only
  let s := scheduledAt F k
  let t := railSlot F top r ord
  have ht := scheduled_templateArms_tags (scheduledAt_mem F k)
  have filt := templateArms_filter_eq F k t
  change (routedTemplateArms s).filter _ = _ at filt
  have l := congrArg List.length filt
  have eq : ((routedTemplateArms s).filter (fun a => decide (a.tag=t))).length =
      (findMappedPort id ((routedProgram F).get k) t).toList.length := by
    rw [l]
    cases findMappedPort (id : Name F → Name F) ((routedProgram F).get k) t <;> rfl
  rw [←eq]
  change (if s.top==top then ((opSlots (s.op.map (denseSource F))).filter _).length else 0)=_
  rw [opSlots_map,←ht,List.filter_map,List.filter_map,List.length_map,List.length_map]
  by_cases pg : s.top=top
  · simp only [pg,beq_self_eq_true,if_true]
    congr 1
    apply List.filter_congr
    intro a ha
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,beq_iff_eq,decide_eq_true_eq]
    exact ⟨fun hh => (arm_matches_slot r ord top a).mp ⟨(scheduled_arm_top (scheduledAt_mem F k) ha).trans pg,hh⟩,
      fun hh => (arm_matches_slot r ord top a).mpr hh |>.2⟩
  · simp only [beq_eq_false_iff_ne.mpr pg, Bool.false_eq_true,if_false]
    symm
    rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
    intro a ha yes
    exact pg ((scheduled_arm_top (scheduledAt_mem F k) ha).symm.trans (arm_tag_side r ord top a (of_decide_eq_true yes)))

private theorem sideCount_cons (h : HubRecord) (xs : List HubRecord) (top : Bool) (v : Nat) :
    sideCount (h::xs) top v =
      (if h.top==top then ((opSlots h.op).filter (fun z => z.1==v)).length else 0)+sideCount xs top v := by
  by_cases p : h.top=top <;> simp [sideCount,p]

private theorem slotCount_indices (F : Formula n) (ks : List (OpIndex F)) (r : Rail F)
    (ord : ∀ c,r≠.clause c) (top : Bool) :
    let t := railSlot F top r ord
    sideCount (ks.map (fun k => hubRecord F (scheduledAt F k))) top (denseSource F t.1) =
      (ks.filterMap (fun k => (findMappedPort (id : Name F → Name F) ((routedProgram F).get k) t).map (SlotHit.mk k))).length := by
  dsimp only
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons,sideCount_cons,count_one F k r ord top,ih,List.filterMap_cons]
    cases findMappedPort (id : Name F → Name F) ((routedProgram F).get k) (railSlot F top r ord) <;> simp <;> omega

@[local simp] private theorem filter_all_true (xs : List α) : xs.filter (fun _ => true)=xs := by induction xs <;> simp [*]

private theorem finRange_drop_filter (n d : Nat) :
    (List.finRange n).drop d=(List.finRange n).filter (fun k => decide (d≤k.val)) := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    cases d with
    | zero => simp
    | succ d =>
      rw [List.finRange_succ,List.drop_succ_cons,←List.map_drop,List.filter_cons,List.filter_map,ih]
      simp [Function.comp_def]

private theorem filter_hit_suffix (ops : List (Patch V)) (ks : List (Fin ops.length)) (d : Nat)
    (f : (k : Fin ops.length) → Option (Fin (slotCount (ops.get k)+1))) :
    ((ks.filter (fun k => decide (d≤k.val))).filterMap (fun k => (f k).map (SlotHit.mk k))) =
      ((ks.filterMap (fun k => (f k).map (SlotHit.mk k))).filter (fun h => decide (d≤h.index.val))) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    by_cases keep : d≤k.val <;> cases eqv : f k <;> simp [eqv,keep,ih]

theorem sideCount_suffix (F : Formula n) (d : Nat) (r : Rail F) (ord : ∀ c,r≠.clause c) (top : Bool) :
    let t := railSlot F top r ord
    sideCount ((layoutRecords F).drop d) top (denseSource F t.1) =
      ((routedHits F t).filter (fun h => decide (d≤h.index.val))).length := by
  dsimp only
  have enum : (List.finRange (routedProgram F).length).map (scheduledAt F)=hubProgram F := by
    apply List.ext_getElem
    · simp [hubProgram_length]
    · intro j _ _; simp [scheduledAt]
  unfold layoutRecords
  rw [←enum,List.map_map,←List.map_drop]
  refine (slotCount_indices F ((List.finRange (routedProgram F).length).drop d) r ord top).trans ?_
  rw [finRange_drop_filter,filter_hit_suffix]
  rw [routedHits_eq_id,slotHits_eq_filterMap]

theorem sideCount_page (F : Formula n) (i : RailIndex F)
    (ord : ∀ c,railAt F i≠.clause c) (top : Bool) :
    sideCount (layoutRecords F) top (denseSource F (railSlot F top (railAt F i) ord).1) =
      ((formulaPage F top).block i).length := by
  have h := sideCount_suffix F 0 (railAt F i) ord top
  simpa using h.trans (by simpa using routed_polygon_hits_length F i ord top)

private theorem descending_rank (xs : List α) (v : α→Nat) (sort : xs.Pairwise (fun a b => v b<v a))
    (j : Fin xs.length) :
    (xs.filter (fun a => decide (v (xs.get j)+1≤v a))).length=j.val := by
  induction xs with
  | nil => exact Fin.elim0 j
  | cons a xs ih =>
    obtain ⟨smaller,sort'⟩ := List.pairwise_cons.mp sort
    refine Fin.cases ?_ (fun k => ?_) j
    · have no : xs.filter (fun x => decide (v a+1≤v x))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx yes
        have := smaller x hx
        have hy := of_decide_eq_true yes
        omega
      simp [no]
    · have lt := smaller _ (xs.get_mem k)
      have bound : v (xs.get k)+1≤v a := lt
      change ((a :: xs).filter (fun x => decide (v (xs.get k)+1≤v x))).length=k.val+1
      rw [List.filter_cons,if_pos (decide_eq_true bound),List.length_cons,ih sort' k]

theorem sideCount_later (F : Formula n) (i : RailIndex F) (ord : ∀ c,railAt F i≠.clause c)
    (top : Bool) (j : SideIndex F i top) :
    let t := railSlot F top (railAt F i) ord
    let hit := armHit F (armIdVal (armName F i top j))
    sideCount ((layoutRecords F).drop (hit.index.val+1)) top (denseSource F t.1)=j.val := by
  let t := railSlot F top (railAt F i) ord
  let hs := routedHits F t
  let index : Fin hs.reverse.length := ⟨j.val,by rw [routed_polygon_hits_length F i ord top]; exact j.isLt⟩
  have sort : hs.Pairwise (fun a b => a.index.val < b.index.val) := by
    have h := slotHits_indices_sorted (id : Name F→Name F) (routedProgram F) t
    rw [←routedHits_eq_id] at h
    exact List.pairwise_map.mp h
  have eqv : hs.reverse.get index=armHit F (armIdVal (armName F i top j)) :=
    routed_polygon_hit_eq_armHit F i ord top j
  dsimp only
  rw [sideCount_suffix]
  have rank := descending_rank hs.reverse (fun h => h.index.val) (List.pairwise_reverse.mpr sort) index
  rw [eqv] at rank
  simpa only [List.filter_reverse,List.length_reverse] using rank

end DiceReduction.Plesnik.Layout
