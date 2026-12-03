import DiceReduction.PlesnikPlaneSpine

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation SlotGraph

def Packet.lower : Packet A→A | .one a | .pair a _ => a

def packetArms (down : Bool) (l r : A→S) : Packet A→List S
  | .one a => [l a,r a]
  | .pair a b => if down then [l b,l a,r b,r a] else [l a,l b,r a,r b]

theorem nest_stars (down : Bool) (g : A→G) (l r : A→S) (ps : List (Packet A)) :
    (nest down g l r ps).stars = ps.map (fun p => (g p.lower,packetArms down l r p)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> cases down <;> simp [nest,Page.stars,packetArms,Packet.lower,ih]

theorem pages_stars (build : X→Page G A) (xs : List X) :
    (pages build xs).stars = xs.flatMap (fun a => (build a).stars) := by
  induction xs <;> simp [pages,Page.stars, *]

/-- One original patch instruction with its actual star name and the
ordered sites shown on the unsmoothed page. The program is stored in
installation order. -/
structure ScheduledHub (F : Formula n) where
  hub : Hub F
  arms : List (Arm F)
  top : Bool
  op : SlotGraph.Patch (Name F)

def ScheduledHub.info {F : Formula n} (s : ScheduledHub F) : Hub F × List (Arm F) := (s.hub,s.arms)

def ScheduledHub.boundary {F : Formula n} (s : ScheduledHub F) : List (Arm F) := if s.top then s.arms.reverse else s.arms

def slabHub {F : Formula n} (j : Fin (columns F)) (p : Packet (Occurrence F)) : ScheduledHub F where
  hub := .slab j p.lower
  arms := packetArms (j.val%2==1) (fun o=>.slab j o false) (fun o=>.slab j o true) p
  top := j.val%2==0
  op := p.op (j.val%2==0) (spanLink F j)

def fanHub (F : Formula n) (o : Occurrence F) : ScheduledHub F :=
  ⟨.fan o,[.fan o false,.fan o true],false,.single (fanLink F o)⟩

def varHub (F : Formula n) (x : Fin n) : ScheduledHub F :=
  ⟨.var x,[.var x true,.var x false],true,.single (Base.variableLink x)⟩

def spareHub (F : Formula n) : ScheduledHub F :=
  ⟨.spare,[.spare true,.spare false],true,.single Base.spareLink⟩

def bySlab (F : Formula n) (j : Fin (columns F)) :=
  (slabPackets F j.val).map (slabHub j)

def hubProgram (F : Formula n) : List (ScheduledHub F) :=
  (List.finRange (columns F)).flatMap (bySlab F) ++ (grouped F).reverse.map (fanHub F) ++
  (List.finRange n).map (varHub F) ++ [spareHub F]

theorem hub_program_ops (F : Formula n) :
    (hubProgram F).map ScheduledHub.op = routedProgram F := by
  have row (j : Fin (columns F)) : (bySlab F j).map ScheduledHub.op =
      slabOps (j.val%2==0) (spanLink F j) ((schedule F)[j.val]?) (orderAt F j.val) := by
    simpa only [bySlab,slabHub,slabPackets,List.map_map,Function.comp_def] using
      packet_ops (j.val%2==0) (spanLink F j) ((schedule F)[j.val]?) (orderAt F j.val)
  simp only [hubProgram,routedProgram,List.map_append,List.map_flatMap,row,List.map_map,Function.comp_def,
    fanHub,varHub,spareHub,List.map_cons,List.map_nil]

theorem slab_hub_order (F : Formula n) (j : Fin (columns F)) :
    (slabPage F j).stars = if j.val%2==1 then ((bySlab F j).map ScheduledHub.info).reverse
      else (bySlab F j).map ScheduledHub.info := by
  by_cases o : j.val%2=1 <;>
    simp [slabPage,nest_stars,bySlab,slabHub,ScheduledHub.info,o]

theorem fan_hub_order (F : Formula n) :
    (fanPage F).stars = (grouped F).reverse.map (fun o=>(fanHub F o).info) := by
  simp [fanPage,nest_stars,Packet.lower,packetArms,fanHub,ScheduledHub.info,List.map_map,Function.comp_def]

private theorem flatSingleton (f : A→B) (xs : List A) : xs.flatMap (fun a=>[f a]) = xs.map f := by
  induction xs <;> simp [ *]

private theorem tail_hubs (F : Formula n) (top : Bool) :
    (tailPage F top).stars = if top then
      ((List.finRange n).map (fun x=>(varHub F x).info) ++ [(spareHub F).info]) else
      (grouped F).reverse.map (fun o=>(fanHub F o).info) := by
  cases top <;> simp [tailPage,Page.stars,pages_stars,varPage,sparePage,fan_hub_order,
    varHub,spareHub,ScheduledHub.info,flatSingleton]

private theorem row_census (F : Formula n) (j : Fin (columns F)) :
    ((layer true j).stars ++ (layer false j).stars).Perm ((bySlab F j).map ScheduledHub.info) := by
  by_cases even : j.val%2=0
  · have notOdd : j.val%2≠1 := by omega
    simp [layer,active,even,Page.stars,slab_hub_order,notOdd]
  · have odd : j.val%2=1 := by omega
    simp [layer,active,even,Page.stars,slab_hub_order,odd,List.reverse_perm]

theorem hub_census (F : Formula n) :
    ((railPage F true).stars ++ (railPage F false).stars).Perm ((hubProgram F).map ScheduledHub.info) := by
  have combine {A : Type} (x y z t : List A) :
      (x++y++(z++t)).Perm ((x++z)++(y++t)) := by
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁:=y) (l₂:=z)).append_right t).append_left x
  have rows (js : List (Fin (columns F))) :
      ((js.flatMap (fun j => (layer true j).stars)) ++ (js.flatMap (fun j => (layer false j).stars))).Perm
      ((js.flatMap (bySlab F)).map ScheduledHub.info) := by
    induction js with
    | nil => exact .refl _
    | cons j js ih =>
      simp only [List.flatMap_cons,List.map_append]
      exact (combine ..).trans ((row_census F j).append ih)
  simp only [railPage,Page.stars,pages_stars,tail_hubs,if_true,if_false,Bool.false_eq_true,hubProgram,
    List.map_append,List.map_map,Function.comp_def,List.map_cons,List.map_nil]
  apply (combine ..).trans
  have extra := (List.perm_append_comm
    (l₁:=(List.finRange n).map (fun x=>(varHub F x).info) ++ [(spareHub F).info])
    (l₂:=(grouped F).reverse.map (fun o=>(fanHub F o).info)))
  simpa only [List.append_assoc] using (rows (List.finRange (columns F))).append extra

/-- Actual clockwise center ring of the four-spoke crossing (cyclic
starting site is fixed by the coarse ring). The original installation
chooses opposite orientations for its second arc on alternating slabs. -/
theorem cross_shape {F : Formula n} (j : Fin (columns F)) (a b : Occurrence F) :
    let s := slabHub j (.pair a b)
    let w := fun o => Arm.slab j o false
    let e := fun o => Arm.slab j o true
    (s.boundary = if j.val%2=0 then [e b,e a,w b,w a] else [w b,w a,e b,e a]) ∧
    s.op = .crossing (spanLink F j a) (if j.val%2=0 then (spanLink F j b).swap else spanLink F j b) := by
  by_cases even : j.val%2=0
  · have no : j.val%2≠1 := by omega
    simp [ScheduledHub.boundary,slabHub,packetArms,Packet.op,even,no]
  · have yes : j.val%2=1 := by omega
    simp [ScheduledHub.boundary,slabHub,packetArms,Packet.op,even,yes]

theorem hub_arms {F : Formula n} {h : ScheduledHub F} (present : h ∈ hubProgram F) :
    h.arms≠[] ∧ ∀ a∈h.arms, a.top=h.top := by
  simp only [hubProgram,List.mem_append,List.mem_map,List.mem_singleton,List.mem_flatMap,bySlab] at present
  rcases present with ((⟨j,_,p,_,rfl⟩|⟨o,_,rfl⟩)|⟨x,_,rfl⟩)|rfl
  · cases p with
    | one o => simp [slabHub,packetArms,Arm.top]
    | pair a b =>
      by_cases odd : j.val%2=1 <;> simp [slabHub,packetArms,Arm.top,odd]
  · simp [fanHub,Arm.top]
  · simp [varHub,Arm.top]
  · simp [spareHub,Arm.top]

theorem hub_on_page (F : Formula n) (top : Bool) (key : Hub F × List (Arm F)) :
    key ∈ (railPage F top).stars ↔ ∃ h∈hubProgram F, h.info=key ∧ h.top=top := by
  have side {s : ScheduledHub F} (hs : s∈hubProgram F) {which} (source : s.info∈(railPage F which).stars) :
      s.top=which := by
    have valid := hub_arms hs
    obtain ⟨a,as,list⟩ := List.exists_cons_of_ne_nil valid.1
    have touch : a∈s.arms := list ▸ (by simp)
    have inside : a∈(railPage F which).stars.flatMap Prod.snd :=
      List.mem_flatMap.mpr ⟨s.info,source,touch⟩
    have onPage := (railPage F which).star_sites.mem_iff.mp inside
    exact (valid.2 a touch).symm.trans ((arm_on_page a which).mp onPage)
  constructor
  · intro source
    have member : key∈(railPage F true).stars ++ (railPage F false).stars := by
      cases top with
      | false => exact List.mem_append_right _ source
      | true => exact List.mem_append_left _ source
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ((hub_census F).mem_iff.mp member)
    exact ⟨s,hs,rfl,side hs source⟩
  · rintro ⟨s,hs,rfl,rfl⟩
    have present := (hub_census F).mem_iff.mpr (List.mem_map.mpr ⟨s,hs,rfl⟩)
    rcases List.mem_append.mp present with u|l
    · rwa [side hs u]
    · rwa [side hs l]

private theorem low_sites (xs : List (Packet A)) :
    (xs.map Packet.lower).Sublist (xs.flatMap Packet.west) := by
  induction xs with
  | nil => exact .slnil
  | cons p xs ih =>
    cases p with
    | one a => exact ih.cons₂ _
    | pair a b => exact (ih.cons _).cons₂ _

theorem hub_ids_unique (F : Formula n) : ((hubProgram F).map ScheduledHub.hub).Nodup := by
  have row {j : Fin (columns F)} : ((bySlab F j).map ScheduledHub.hub).Nodup := by
    have word : (orderAt F j.val).Nodup :=
      (route_perm ((schedule F).take _) (occurrences F)).symm.nodup (occ_unique F)
    have nd : ((slabPackets F j.val).map Packet.lower).Nodup :=
      (show ((slabPackets F j.val).flatMap Packet.west).Nodup from (slab_banks F j.val).1 ▸ word).sublist (low_sites _)
    simpa [bySlab,slabHub,List.map_map,Function.comp_def] using
      nd.map (Hub.slab j) (fun a b ne eqv => ne ((Hub.slab.inj eqv).2))
  have slabs : (((List.finRange (columns F)).flatMap (bySlab F)).map ScheduledHub.hub).Nodup := by
    rw [List.map_flatMap]
    apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => row,(fin_unique _).imp ?_⟩
    intro i j diff a ha b hb eqv
    simp only [bySlab,List.map_map,Function.comp_def,List.mem_map,slabHub] at ha hb
    obtain ⟨_,_,rfl⟩ := ha; obtain ⟨_,_,rfl⟩ := hb
    exact diff (Hub.slab.inj eqv).1
  have nonSlab {a} (h : a∈((List.finRange (columns F)).flatMap (bySlab F)).map ScheduledHub.hub) :
      ∃ j o, a=Hub.slab j o := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,_,rowMem⟩ := List.mem_flatMap.mp hs
    obtain ⟨p,_,eqv⟩ := List.mem_map.mp rowMem
    subst s; exact ⟨_,_,rfl⟩
  let gs := (grouped F).reverse
  have gu : gs.Nodup := (List.reverse_perm _).symm.nodup ((grouped_perm F).symm.nodup (occ_unique F))
  have tails : (gs.map (Hub.fan (F:=F)) ++ (List.finRange n).map (Hub.var (F:=F)) ++ [Hub.spare (F:=F)]).Nodup := by
    have f : (gs.map (Hub.fan (F:=F))).Nodup := gu.map (Hub.fan (F:=F)) (fun _ _ ne eqv => ne (Hub.fan.inj eqv))
    have v : ((List.finRange n).map (Hub.var (F:=F))).Nodup := (fin_unique n).map (Hub.var (F:=F)) (fun _ _ ne eqv => ne (Hub.var.inj eqv))
    simp only [List.Nodup,List.pairwise_append] at f v ⊢
    exact ⟨⟨f,v,fun a ha b hb eqv => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      cases eqv⟩,by simp,fun a ha b hb eqv => by
      obtain rfl : b = Hub.spare := by simpa using hb
      rcases List.mem_append.mp ha with x|y
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp x; cases eqv
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp y; cases eqv⟩
  simp only [hubProgram,List.map_append,List.map_map,Function.comp_def,fanHub,varHub,spareHub,
    List.map_cons,List.map_nil,List.append_assoc]
  apply List.pairwise_append.mpr
  refine ⟨slabs,by simpa only [gs,List.append_assoc] using tails,?_⟩
  intro a ha b hb eqv
  obtain ⟨j,o,rfl⟩ := nonSlab ha
  subst b
  simp at hb

end DiceReduction.Plesnik.Layout