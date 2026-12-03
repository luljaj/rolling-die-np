import DiceReduction.PlesnikRailStations
import DiceReduction.GraphPageRestrict

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation

def railLast (F : Formula n) := F.length + (relayNames F).length + 2*n + 1

theorem rail_count (F : Formula n) : (railStations F).length=railLast F+1 := by
  have count (xs : List (Fin n)) :
      (xs.flatMap (fun i => [(i,true),(i,false)])).length=2*xs.length := by
    induction xs with | nil => rfl | cons i xs ih => simp [ih]; omega
  simp [railStations,railLast,buckets,count]; omega

def railAt (F : Formula n) (i : Fin (railLast F + 1)) : Rail F :=
  (railStations F)[i.val]'(by rw [rail_count]; exact i.isLt)

theorem rail_enumerated (F : Formula n) :
    (List.finRange (railLast F+1)).map (railAt F)=railStations F := by
  apply List.ext_getElem
  · simp [rail_count]
  · intro i ha hb; simp [railAt]

abbrev SiteOn (F : Formula n) (top : Bool) := {a : Arm F // a∈(railPage F top).word}

def formulaPage (F : Formula n) (top : Bool) : PageBlocks (Hub F) (SiteOn F top) (railLast F) :=
  restrictBlocks (railPage F top) (fun i=>stationArms F top (railAt F i))
    (by rw [←station_order,←rail_enumerated]; simp [List.flatMap_map,Function.comp_def])
    (rail_page_unique F top)

theorem page_block_values (F : Formula n) (top : Bool) (i) :
    ((formulaPage F top).block i).map Subtype.val = stationArms F top (railAt F i) := by
  simp [formulaPage,restrictBlocks,List.map_pmap]

theorem page_stars_values (F : Formula n) (top : Bool) :
    (formulaPage F top).page.stars.map (fun s => (s.1,s.2.map Subtype.val))=(railPage F top).stars :=
  Page.restrict_stars ..

abbrev FormulaDart (F : Formula n) := SpineDart (railLast F) (SiteOn F true) (SiteOn F false)
abbrev FormulaFace (F : Formula n) := Option (SiteOn F true) ⊕ Option (SiteOn F false)

def formulaSpine (F : Formula n) : Rotation.Map (FormulaDart F) (FormulaFace F) :=
  Spine.map (formulaPage F true) (formulaPage F false)

theorem formula_spine_sphere (F : Formula n) : Sphere (formulaSpine F) :=
  Spine.sphere (formulaPage F true) (formulaPage F false)

/-- The actual rail station touched by a named arm. -/
def Arm.station {F : Formula n} : Arm F→Rail F
  | .slab j o true => .relay j o
  | .slab j o false =>
    if h : j.val=0 then .clause o.1 else .relay ⟨j.val-1,by have := j.isLt; omega⟩ o
  | .fan o false => .relay (lastCol F) o
  | .fan o true => .variable (target F o).1 (target F o).2
  | .var x b => .variable x b
  | .spare b => .spare b

def Arm.top {F : Formula n} : Arm F→Bool
  | .slab j _ _ => j.val%2==0
  | .fan _ _ => false
  | .var _ _ | .spare _ => true

theorem station_owns {F : Formula n} (r : Rail F) (top : Bool) (a : Arm F)
    (h : a∈stationArms F top r) : a.station = r ∧ a.top=top := by
  cases r with
  | clause i =>
    cases top with
    | false => simp [stationArms] at h
    | true =>
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
      simp [Arm.station,Arm.top,firstCol]
  | relay j o =>
    by_cases yes : active top j=true
    · have eqv : a=.slab j o true := by simpa [stationArms,yes] using h
      subst a
      exact ⟨rfl,beq_iff_eq.mp yes⟩
    · by_cases more : j.val+1<columns F
      · have eqv : a=.slab ⟨j.val+1,more⟩ o false := by simpa [stationArms,yes,more] using h
        subst a
        have old : (j.val%2==0)≠top := fun eqv => yes (beq_iff_eq.mpr eqv)
        refine ⟨by simp [Arm.station],?_⟩
        cases top <;> simp [Arm.top] at old ⊢ <;> omega
      · have eqv : a=.fan o false := by simpa [stationArms,yes,more] using h
        subst a
        have last : j.val+1=columns F := by have := j.isLt; omega
        have iden : lastCol F = j := Fin.ext (by dsimp [lastCol]; omega)
        have even : j.val%2=0 := by have := (columns_info F).2.2.2; omega
        have selected : top=false := by cases top <;> simp_all [active]
        simp [Arm.station,Arm.top,iden,selected]
  | «variable» x b =>
    cases top with
    | true => have eqv : a=.var x b := by simpa [stationArms] using h
              subst a; exact ⟨rfl,rfl⟩
    | false =>
      obtain ⟨o,ho,rfl⟩ := List.mem_map.mp h
      have goal := of_decide_eq_true (List.mem_filter.mp ho).2
      simp [Arm.station,Arm.top,goal]
  | spare b =>
    cases top with
    | false => simp [stationArms] at h
    | true => have eqv : a=.spare b := by simpa [stationArms] using h
              subst a; exact ⟨rfl,rfl⟩

theorem relay_names_unique (F : Formula n) : (relayNames F).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun j _ => (east_unique F j).map _ (fun _ _ ne e => ne (congrArg Prod.snd e)),
    (fin_unique _).imp ?_⟩
  intro a b ne x hx y hy eqv
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact ne (congrArg Prod.fst eqv)

theorem rail_stations_unique (F : Formula n) : (railStations F).Nodup := by
  have vs : (List.finRange F.length).Nodup := fin_unique _
  have rs := relay_names_unique F
  have bs := bucket_nodup n
  simp [railStations,List.Nodup,List.pairwise_append,List.pairwise_map,List.forall_mem_append,
    List.forall_mem_map] at vs rs bs ⊢
  (repeat' apply And.intro) <;> first
    | assumption
    | (intro u hu d hd eqv; subst d; simp at hd)
    | (apply rs.imp; intro a b ne h₁ h₂; exact ne (Prod.ext h₁ h₂))
    | (apply bs.imp; intro a b ne h₁ h₂; exact ne (Prod.ext h₁ h₂))
    | (intro a x cut; rcases cut with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp)
    | (intro a j i k _ eqv b hit same; subst a; subst b; simp at hit)

theorem rail_station_present (F : Formula n) (r : Rail F) : r∈railStations F := by
  cases r with
  | clause i => simp [railStations,fin_present]
  | relay j o =>
    have h : (j,o)∈relayNames F := by
      have hit := List.getElem_mem (relayId F j o).isLt
      change (relayNames F)[(relayId F j o).val]∈relayNames F at hit
      rwa [relay_lookup] at hit
    simp [railStations,h]
  | «variable» x b => simp [railStations,bucket_all]
  | spare b => cases b <;> simp [railStations]

def railIndex (F : Formula n) (r : Rail F) : Fin (railLast F+1) :=
  ⟨(railStations F).idxOf r,rail_count F ▸ List.idxOf_lt_length (rail_station_present F r)⟩

theorem railAt_index (F : Formula n) (r : Rail F) : railAt F (railIndex F r)=r := by
  have lookup {A : Type} [DecidableEq A] {xs : List A} {a} (mem : a∈xs) :
      xs[xs.idxOf a]?=some a := by
    induction xs with
    | nil => simp at mem
    | cons x xs ih =>
      by_cases e : x=a
      · subst x; simp
      · simpa [List.idxOf_cons,beq_eq_false_iff_ne.mpr e] using ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
  apply Option.some.inj
  exact (List.getElem?_eq_getElem (h:=List.idxOf_lt_length (rail_station_present F r))).symm.trans
    (lookup (rail_station_present F r))

theorem actual_arm {F : Formula n} (a : Arm F) : a∈stationArms F a.top a.station := by
  cases a with
  | slab j o east =>
    cases east with
    | true => simp [Arm.top,Arm.station,stationArms,active]
    | false =>
      obtain ⟨k,hk⟩ := j
      cases k with
      | zero =>
        obtain ⟨i,pos⟩ := o
        simp [Arm.station,Arm.top,firstCol,stationArms,fin_present]
      | succ k =>
        by_cases even : k%2=0
        · have opposite : (k+1)%2≠0 := by omega
          simp [Arm.top,Arm.station,active,stationArms,even,opposite,hk]
        · have opposite : (k+1)%2=0 := by omega
          simp [Arm.top,Arm.station,active,stationArms,even,opposite,hk]
  | fan o east =>
    cases east with
    | true => simp [Arm.top,Arm.station,stationArms,Base.occurrences_all]
    | false =>
      have positive := (columns_info F).1
      have parity := (columns_info F).2.2.2
      have even : (columns F-1)%2=0 := by omega
      have terminal : ¬ columns F-1+1<columns F := by omega
      simp [Arm.top,Arm.station,stationArms,active,lastCol,even,terminal]
  | var x b => simp [Arm.top,Arm.station,stationArms]
  | spare b => simp [Arm.top,Arm.station,stationArms]

theorem arm_on_page {F : Formula n} (a : Arm F) (top) : a ∈ (railPage F top).word ↔ a.top=top := by
  rw [←station_order]
  constructor
  · intro h
    obtain ⟨r,_,mem⟩ := List.mem_flatMap.mp h
    exact (station_owns r top a mem).2
  · rintro rfl
    exact List.mem_flatMap.mpr ⟨_,rail_station_present F a.station,actual_arm a⟩

theorem arm_at {F : Formula n} (a : Arm F) (top) (r) :
    a∈stationArms F top r ↔ a.station=r ∧ a.top=top := by
  refine ⟨station_owns r top a,?_⟩
  rintro ⟨rfl,rfl⟩; exact actual_arm a

end DiceReduction.Plesnik.Layout
