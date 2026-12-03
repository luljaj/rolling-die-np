import DiceReduction.FormulaLayoutStationIndex

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation SlotGraph PortGraphs FormulaLayoutBit

attribute [local irreducible] routedProgram hubProgram railInternal formulaSpokes hubPiece hubPlacement

private def boundaryValue (m : Nat) (hs : List HubRecord) (k : Nat) (top : Bool) (v : Nat) (dest : Bool) : EndCode :=
  if v < 24*m then
    let lit := v%24/8
    if dest then clauseEndCode (v/24) (35+lit) false else clauseEndCode (v/24) (12*lit) true
  else
    let upper := sideCount hs true v
    let lower := sideCount hs false v
    let a := sideCount (hs.drop (k+1)) top v
    let point := if top then a+1 else upper+lower+1-a
    let i := m+(v-24*m)/2
    if top==dest then polygonEndCode i (upper+1) point false else polygonEndCode i (upper+1) (point-1) true

private def armDart {F : Formula n} (s : SpokeData F) (a : Arm F) (dest : Bool) : SurfaceDart s :=
  .inl (if dest then slotDestDart s.spokes a else slotSourceDart s.spokes a)

private def armCode {F : Formula n} (a : Arm F) (dest : Bool) :=
  boundaryValue F.length (layoutRecords F) (armHit F a).index.val a.top (denseSource F a.tag.1) dest

private theorem arm_cases (F : Formula n) (a : Arm F) :
    (∃ c j, a = .slab (firstCol F) (c,j) false) ∨
    ∃ (i : RailIndex F) (_ : ∀ c,railAt F i≠.clause c) (top : Bool) (j : SideIndex F i top),
      a=armIdVal (armName F i top j) := by
  let i := railIndex F a.station
  have eqr : railAt F i=a.station := railAt_index F _
  by_cases hc : ∃ c, a.station=.clause c
  · obtain ⟨c,hc⟩ := hc
    have ha := actual_arm a
    rw [hc] at ha
    by_cases ht : a.top=true
    · simp [stationArms,ht] at ha
      obtain ⟨j,eq⟩ := ha
      exact Or.inl ⟨c,j,eq.symm⟩
    · simp [stationArms,ht] at ha
  · have ha : a∈(((formulaPage F a.top).block i).map Subtype.val) := by
      rw [page_block_values,eqr]; exact actual_arm a
    obtain ⟨b,hb,ev⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem hb
    refine Or.inr ⟨i,fun c e => hc ⟨c,eqr.symm.trans e⟩,a.top,⟨j,hj⟩,?_⟩
    rw [armIdVal_armName]; exact (congrArg Subtype.val eq).trans ev |>.symm

private theorem armCode_clause (F : Formula n) (s : SpokeData F) (c : Fin F.length) (j : Fin 3) (dest : Bool) :
    let a := Arm.slab (firstCol F) (c,j) false
    encodeEnd s (armDart s a dest)=armCode a dest := by
  let i := railIndex F (.clause c)
  let a := Arm.slab (firstCol F) (c,j) false
  have ht : a.tag=(.literal c j,false) := by simp [a,Arm.tag,spanLink,prior,firstCol]
  have ⟨page,first,last,_⟩ := clause_bypass_stubs F s c j
  have ei : i.val=c.val := railIndex_val F _
  have hj := j.isLt
  have hc := c.isLt
  have lt : 24*c.val+8*j.val<24*F.length := by omega
  have div : (24*c.val+8*j.val)/24=c.val := by omega
  have modv : (24*c.val+8*j.val)%24/8=j.val := by omega
  dsimp only
  change encodeEnd s (armDart s a dest)=armCode a dest
  have one := encode_clause_end s i (railAt_index F (.clause c)) (clauseFirst j).1 false
  have two := encode_clause_end s i (railAt_index F (.clause c)) (clauseLast j).1 true
  cases dest
  · unfold armDart armCode
    simp only [Bool.false_eq_true,if_false,slotSourceDart,show a.top=true from page,if_true,show s.spokes.last (armId a)=_ from last,
      boundaryValue,ht,denseSource_literal,lt,div,modv]
    simpa only [ei,clauseLast] using two
  · unfold armDart armCode
    simp only [if_true,slotDestDart,show a.top=true from page,show s.spokes.first (armId a)=_ from first,
      boundaryValue,ht,denseSource_literal,lt,div,modv]
    simpa only [ei,clauseFirst] using one


private theorem armCode_polygon (F : Formula n) (s : SpokeData F) (i : RailIndex F)
    (ord : ∀ c,railAt F i≠.clause c) (top : Bool) (j : SideIndex F i top) (dest : Bool) :
    let a := armIdVal (armName F i top j)
    encodeEnd s (armDart s a dest)=armCode a dest := by
  let a := armIdVal (armName F i top j)
  let t := railSlot F top (railAt F i) ord
  let v := denseSource F t.1
  have pg : a.top=top := by
    rw [show a=(((formulaPage F top).block i).get j).val from armIdVal_armName F i top j]
    exact (arm_on_page _ top).mp (((formulaPage F top).block i).get j).property
  have hh := routed_polygon_hit_eq_armHit F i ord top j
  have mem : armHit F a∈routedHits F t :=
    List.mem_reverse.mp (hh ▸ List.getElem_mem _)
  have tag : a.tag=t := by
    have spec := (routedHits_mem_iff F t (armHit F a)).mp mem
    rw [←hitArm_tag,hitArm_armHit] at spec; exact spec
  have co := ordinary_source F i ord top
  have ge := ordinary_index_ge F i ord
  have vertex : v=24*F.length+2*(i.val-F.length) := co
  have node : ¬ v<24*F.length := by omega
  have coord : F.length+(v-24*F.length)/2=i.val := by omega
  have side (u : Bool) : sideCount (layoutRecords F) u v=((formulaPage F u).block i).length := by
    rw [show v=denseSource F (railSlot F u (railAt F i) ord).1 from vertex.trans (ordinary_source F i ord u).symm]
    exact sideCount_page F i ord u
  have later : sideCount ((layoutRecords F).drop ((armHit F a).index.val+1)) top v=j.val := sideCount_later F i ord top j
  let point := armPoint F i top j
  have pos : point.val>0 := by
    have lt := j.isLt
    cases top <;> dsimp [point,armPoint,polygonSize] at * <;> omega
  have prev : (spinePrev point).val=point.val-1 := by
    simp [spinePrev,Nat.ne_of_gt pos]
  have code : armCode a dest =
      (if top==dest then polygonEndCode i.val (exitPoint F i).val point.val false
        else polygonEndCode i.val (exitPoint F i).val (spinePrev point).val true) := by
    unfold armCode
    rw [pg,tag]
    change boundaryValue F.length (layoutRecords F) (armHit F a).index.val top v dest=_
    rw [boundaryValue,if_neg node,side true,side false,later,coord,prev]
    cases top <;> cases dest <;> rfl
  have stubs := arm_stubs s i ord top j
  let w := polygonPlacement F i ord
  suffices phys : armDart s a dest =
      Sum.inl (if top==dest then polyEnd w point false else polyEnd w (spinePrev point) true) by
    change encodeEnd s (armDart s a dest)=armCode a dest
    rw [phys,code]
    split <;> exact encode_polygon_end s i ord _ _
  cases dest <;> simp only [armDart,a,Bool.false_eq_true,if_false,if_true,slotSourceDart_armName,
    slotDestDart_armName,stubs.1,stubs.2]
  all_goals cases top <;> rfl

private theorem encode_armDart (F : Formula n) (s : SpokeData F) (a : Arm F) (dst : Bool) :
    encodeEnd s (armDart s a dst)=armCode a dst := by
  rcases arm_cases F a with ⟨c,j,rfl⟩|⟨i,o,t,j,rfl⟩
  · exact armCode_clause F s c j dst
  · exact armCode_polygon F s i o t j dst


private theorem record_port (F : Formula n) (k : OpIndex F) (j : Fin (slotCount ((routedProgram F).get k)+1)) :
    let a := hitArm F ⟨k,j⟩
    (opSlots (hubRecord F (scheduledAt F k)).op)[j.val]?=some (denseSource F a.tag.1,a.tag.2) := by
  let s := scheduledAt F k
  have ht := scheduled_templateArms_tags (scheduledAt_mem F k)
  have bound : j.val<(templateArms s).length := by
    rw [←routedTemplateArms_eq_templateArms,routedTemplateArms_length (scheduledAt_mem F k),scheduledAt_op]
    exact j.isLt
  change (opSlots (s.op.map (denseSource F)))[j.val]?=_
  rw [opSlots_map,←ht,List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem bound]
  rfl

private theorem boundary_at_hit (F : Formula n) (h : HubIndex F) (j : Fin (slotCount (hubOp F h)+1)) (dst : Bool) :
    let k := hubToOp F h
    let hit : SlotHit (routedProgram F) := ⟨k,j⟩
    let p := 2*j.val+dst.toNat
    layoutBoundaryEnd F.length (layoutRecords F) k.val (hubRecord F (scheduledAt F k)) p = armCode (hitArm F hit) dst := by
  let k := hubToOp F h
  let a := hitArm F ⟨k,j⟩
  let z := hubRecord F (scheduledAt F k)
  have p : (2*j.val+dst.toNat)/2=j.val := by cases dst <;> simp <;> omega
  have b : ((2*j.val+dst.toNat)%2==1)=dst := by cases dst <;> simp <;> omega
  have tag := record_port F k j
  have page := hitArm_page F (⟨k,j⟩ : SlotHit (routedProgram F))
  change boundaryValue F.length (layoutRecords F) k.val z.top
    (((opSlots z.op)[(2*j.val+dst.toNat)/2]?).getD (0,false)).1 ((2*j.val+dst.toNat)%2==1)=armCode a dst
  rw [p,b,show (opSlots z.op)[j.val]?=some (denseSource F a.tag.1,a.tag.2) from tag]
  unfold armCode a
  rw [armHit_hitArm,page]
  rfl

/-- Every boundary digit of every installed hub reads the same directed dart
as the numerical station lookup, including repeated hits along one rail. -/
theorem encode_hub_boundary (F : Formula n) (s : SpokeData F) (h : HubIndex F)
    (p : Fin (2*slotCount (hubOp F h)+2)) :
    encodeEnd s (hubPortDart s h p)=layoutBoundaryEnd F.length (layoutRecords F)
      (hubToOp F h).val (hubRecord F (scheduledAt F (hubToOp F h))) p.val := by
  let j : Fin (slotCount (hubOp F h)+1) := ⟨p.val/2,by have := p.isLt; omega⟩
  let k := hubToOp F h
  let a := hitArm F (⟨k,j⟩ : SlotHit (routedProgram F))
  by_cases even : p.val%2=0
  · have hp : p=srcStub j := Fin.ext (show p.val=2*(p.val/2) by omega)
    rw [hp,hubPortDart_src_eq]
    change encodeEnd s (armDart s a false)=_
    exact (encode_armDart F s a false).trans (boundary_at_hit F h j false).symm
  · have hp : p=dstStub j := Fin.ext (show p.val=2*(p.val/2)+1 by omega)
    rw [hp,hubPortDart_dst_eq]
    change encodeEnd s (armDart s a true)=_
    exact (encode_armDart F s a true).trans (boundary_at_hit F h j true).symm

end DiceReduction.Plesnik.Layout
