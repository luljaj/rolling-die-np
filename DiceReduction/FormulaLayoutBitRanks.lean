import DiceReduction.FormulaLayoutBitRouting
import DiceReduction.FormulaLayoutOrdinals

namespace DiceReduction.FormulaLayoutBit
open Plesnik Plesnik.Layout Plesnik.SlotGraph

def serpentRank (width column lane : Nat) :=
  column*width+(if column%2=0 then width-1-lane else lane)

theorem laneCount (F : Formula n) (j : Nat) : (orderAt F j).length=3*F.length := by
  rw [orderAt,(route_perm _ _).length_eq]
  simpa using congrArg List.length (occurrences_numbered F)

private theorem flatRow {xs : List A} (row : A → List B) (width : Nat)
    (hr : ∀ a,(row a).length=width) (j i : Nat) (a : A) (x : B)
    (hc : xs[j]?=some a) (hx : (row a)[i]?=some x) :
    (xs.flatMap row)[j*width+i]?=some x := by
  induction xs generalizing j with
  | nil => simp at hc
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hc
      subst b
      have hi : i<width := by rw [←hr a];exact List.getElem?_eq_some_iff.mp hx |>.1
      simp [List.getElem?_append,hi,hr,hx]
    | succ j =>
      have h := ih j (by simpa using hc)
      have e : (j+1)*width+i-width=j*width+i := by rw [Nat.succ_mul];omega
      have ge : ¬(j+1)*width+i<width := by rw [Nat.succ_mul];omega
      simpa [List.getElem?_append,hr,ge,e] using h

theorem relay_at_serpent (F : Formula n) (j : Fin (columns F)) (i : Nat) (o : Occurrence F)
    (ho : (serpent F j)[i]?=some o) :
    (relayId F j o).val = j.val*(3*F.length)+i := by
  have len (u : Fin (columns F)) : ((serpent F u).map (u,·)).length=3*F.length := by
    simp only [List.length_map,serpent];split <;> simp [laneCount]
  have hit := flatRow (xs:=List.finRange (columns F)) (fun u => (serpent F u).map (u,·)) _
    len j.val i j (j,o) (by simp) (by simp [ho])
  change (relayNames F)[j.val*(3*F.length)+i]?=some (j,o) at hit
  obtain ⟨bound,hh⟩ := List.getElem?_eq_some_iff.mp hit
  have eq := relay_id_get F ⟨_,bound⟩
  change relayId F (relayNames F)[j.val*(3*F.length)+i].1 (relayNames F)[j.val*(3*F.length)+i].2=_ at eq
  rw [hh] at eq
  exact congrArg Fin.val eq

theorem relay_at_lane (F : Formula n) (j : Fin (columns F)) (i : Nat) (o : Occurrence F)
    (ho : (orderAt F (j.val+1))[i]?=some o) :
    (relayId F j o).val=serpentRank (3*F.length) j.val i := by
  apply relay_at_serpent
  unfold serpent
  by_cases e : j.val%2=0
  · simp only [e,if_true]
    have hi := List.getElem?_eq_some_iff.mp ho |>.1
    rw [List.getElem?_reverse' (j:=i) (by rw [laneCount] at *;omega)]
    exact ho
  · simpa [e] using ho

def relaySource (m j i : Nat) := 24*m+2*serpentRank (3*m) j i

def westSource (m j i : Nat) := if j=0 then 8*i else relaySource m (j-1) i

theorem west_at_rank (F : Formula n) (j : Fin (columns F)) (i : Nat) (o : Occurrence F)
    (h : (orderAt F j.val)[i]?=some o) :
    denseSource F (prior F j o)=westSource F.length j.val i := by
  unfold prior westSource
  split
  · next e =>
      rw [e] at h
      change (occurrences F)[i]?=some o at h
      have h' : ((occurrences F).map occurrenceId)[i]?=some (occurrenceId o) := by simp [h]
      rw [occurrences_numbered] at h'
      have hi := List.getElem?_eq_some_iff.mp h' |>.1
      have hval := List.getElem?_eq_some_iff.mp h' |>.2
      simp only [List.getElem_range] at hval
      simp [e,denseSource_literal,hval,occurrenceId];omega
  · next e =>
      rw [denseSource_relay]
      unfold relaySource
      congr 2
      apply relay_at_lane
      simpa [show j.val-1+1=j.val by omega] using h

def spanAt (m j west east : Nat) : Coupling Nat :=
  ((westSource m j west,false),(relaySource m j east,true))

theorem span_at_ranks (F : Formula n) (j : Fin (columns F)) (o : Occurrence F) (w e : Nat)
    (hw : (orderAt F j.val)[w]?=some o) (he : (orderAt F (j.val+1))[e]?=some o) :
    (((denseSource F (spanLink F j o).1.1,(spanLink F j o).1.2),
      (denseSource F (spanLink F j o).2.1,(spanLink F j o).2.2)) : Coupling Nat)=spanAt F.length j.val w e := by
  simp [spanLink,spanAt,west_at_rank F j w o hw,denseSource_relay,relay_at_lane F j e o he,relaySource]

def singleAt (m j i : Nat) : HubRecord := ⟨j%2==0,.single (spanAt m j i i)⟩

def crossingAt (m j i : Nat) : HubRecord :=
  let b := spanAt m j (i+1) i
  ⟨j%2==0,.crossing (spanAt m j i (i+1)) (if j%2==0 then b.swap else b)⟩

def byPacketShape (m j : Nat) : Nat → List (Packet A) → List HubRecord
  | _,[] => []
  | i,.one _::ps => singleAt m j i :: byPacketShape m j (i+1) ps
  | i,.pair _ _::ps => crossingAt m j i :: byPacketShape m j (i+2) ps

private theorem pairCongr (f : A→B→C) {a a' : A} {b b' : B} (ea : a=a') (eb : b=b') :
    f a b=f a' b' := by rw [ea,eb]

private theorem packetPositions (F : Formula n) (j : Fin (columns F)) (ps : List (Packet (Occurrence F))) (i : Nat)
    (w : ∀ k o,(ps.flatMap Packet.west)[k]?=some o → (orderAt F j.val)[i+k]?=some o)
    (e : ∀ k o,(ps.flatMap Packet.east)[k]?=some o → (orderAt F (j.val+1))[i+k]?=some o) :
    ps.map (hubRecord F ∘ slabHub j)=byPacketShape F.length j.val i ps := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | one a =>
      have hw := w 0 a rfl
      have he := e 0 a rfl
      simp only [Nat.add_zero] at hw he
      have l := span_at_ranks F j a i i hw he
      simp only [List.map_cons,byPacketShape]
      congr 1
      · exact congrArg (fun c => HubRecord.mk (j.val%2==0) (.single c)) l
      · apply ih <;> intro k o h
        · simpa [Nat.add_assoc,Nat.add_comm 1 k] using w (k+1) o h
        · simpa [Nat.add_assoc,Nat.add_comm 1 k] using e (k+1) o h
    | pair a b =>
      have hwa := w 0 a rfl
      have heb := e 0 b rfl
      simp only [Nat.add_zero] at hwa heb
      have la := span_at_ranks F j a i (i+1) hwa (e 1 a rfl)
      have lb := span_at_ranks F j b (i+1) i (w 1 b rfl) heb
      simp only [List.map_cons,byPacketShape]
      congr 1
      · by_cases even : j.val%2=0
        · simpa only [Function.comp_apply,hubRecord,slabHub,Packet.op,even,beq_self_eq_true,if_true,
            crossingAt,Patch.map] using pairCongr (fun c d => HubRecord.mk true (.crossing c d.swap)) la lb
        · have hb : (j.val%2==0)=false := beq_eq_false_iff_ne.mpr even
          simpa only [Function.comp_apply,hubRecord,slabHub,Packet.op,hb,Bool.false_eq_true,if_false,crossingAt,
            Patch.map] using pairCongr (fun c d => HubRecord.mk false (.crossing c d)) la lb
      · apply ih <;> intro k o h
        · simpa [Nat.add_assoc,Nat.add_comm 2 k] using w (k+2) o h
        · simpa [Nat.add_assoc,Nat.add_comm 2 k] using e (k+2) o h

def rankCell (m j k p : Nat) : List HubRecord :=
  if p=k then [crossingAt m j p] else if p=k+1 then [] else [singleAt m j p]

private theorem noCrossCells (m j k start len : Nat)
    (h : start+len≤k ∨ k+1<start) :
    (List.range' start len).flatMap (rankCell m j k) =
      (List.range' start len).map (singleAt m j) := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih =>
    have ne : start≠k := by omega
    have ne' : start≠k+1 := by omega
    rw [List.range'_succ,List.flatMap_cons,List.map_cons,rankCell,if_neg ne,if_neg ne']
    simp only [List.singleton_append,List.cons.injEq,true_and]
    apply ih;omega

private theorem singlesShape (m j start : Nat) (xs : List A) :
    byPacketShape m j start (xs.map .one) = (List.range' start xs.length).map (singleAt m j) := by
  induction xs generalizing start <;> simp [byPacketShape,List.range'_succ, *]

private theorem positionedSwap (m j k start : Nat) (xs : List A) (hk : k+1<xs.length) :
    byPacketShape m j start (packets (some k) xs) =
      (List.range' start xs.length).flatMap (rankCell m j (start+k)) := by
  induction k generalizing xs start with
  | zero =>
    match xs with
    | [] | [_] => simp at hk
    | a::b::xs =>
      simp only [packets,byPacketShape,singlesShape,Nat.add_zero,List.length_cons,List.range'_succ,
        List.flatMap_cons]
      simp [rankCell,show start+1≠start by omega,
        noCrossCells m j start (start+2) xs.length (Or.inr (by omega))]
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons a xs =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at hk
      rw [packets,byPacketShape,ih (start+1) xs hk,List.length_cons,List.range'_succ,List.flatMap_cons]
      simp [rankCell,show start≠start+(k+1) by omega,show start≠start+(k+1)+1 by omega,
        show start+1+k=start+(k+1) by omega]

def numericSlab (m j : Nat) (sched : List Nat) :=
  (List.range (3*m)).flatMap (rankCell m j (sched[j]?.getD (3*m)))

theorem slab_records (F : Formula n) (j : Fin (columns F)) :
    (bySlab F j).map (hubRecord F)=numericSlab F.length j.val (schedule F) := by
  rw [bySlab,List.map_map]
  have h := slab_banks F j.val
  rw [packetPositions F j _ 0 (by simp [h.1]) (by simp [h.2])]
  unfold numericSlab slabPackets
  cases hs : (schedule F)[j.val]? with
  | none => simp [packets,singlesShape,laneCount,List.range_eq_range',noCrossCells]
  | some k =>
    have hk := (occurrence_schedule F).2.1 k (List.mem_of_getElem? hs)
    rw [positionedSwap _ _ _ _ _ (by simpa [laneCount] using hk)]
    simp [laneCount,List.range_eq_range']

theorem groupedCount (F : Formula n) : (grouped F).length=3*F.length := by
  rw [(grouped_perm F).length_eq]
  simpa using congrArg List.length (occurrences_numbered F)

theorem keyAtOccurrence (F : Formula n) (o : Occurrence F) :
    (keys F)[occurrenceId o]?=some (bucketKey (target F o)) := by
  obtain ⟨i,hi,hit⟩ := List.getElem_of_mem (Base.occurrences_all F o)
  have h : ((occurrences F).map occurrenceId)[i]?=some (occurrenceId o) := by
    simp [List.getElem?_eq_getElem hi,hit]
  rw [occurrences_numbered] at h
  have eq := List.getElem?_eq_some_iff.mp h |>.2
  simp only [List.getElem_range] at eq
  simp [keys,←eq,List.getElem?_eq_getElem hi,hit,bucketKey]

def fanAt (m cols rank bucket : Nat) : HubRecord :=
  let base := 24*m
  let w := 3*m
  ⟨false,.single ((base+2*((cols-1)*w+rank),false),(base+2*(cols*w)+2*bucket,true))⟩

def numericFans (m cols : Nat) (ks order : List Nat) :=
  (List.range (3*m)).map fun i =>
    fanAt m cols i (ks[order[3*m-1-i]?.getD 0]?.getD 0)

private theorem mapRange (xs : List A) (f : A→B) (g : Nat→B)
    (h : ∀ i a,xs[i]?=some a → f a=g i) :
    xs.map f=(List.range xs.length).map g := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have ok : i<xs.length := by simpa using hi
    simpa using h i xs[i] (List.getElem?_eq_getElem ok)

theorem fan_records (F : Formula n) :
    ((grouped F).reverse.map (fanHub F)).map (hubRecord F)=
      numericFans F.length (columns F) (keys F) ((grouped F).map occurrenceId) := by
  rw [List.map_map,mapRange _ _ (fun i => fanAt F.length (columns F) i
    ((keys F)[((grouped F).map occurrenceId)[3*F.length-1-i]?.getD 0]?.getD 0))]
  · simp [numericFans,groupedCount]
  intro i o ho
  have hi := List.getElem?_eq_some_iff.mp ho |>.1
  rw [List.length_reverse,groupedCount] at hi
  have hv : (grouped F)[3*F.length-1-i]?=some o := by
    rw [List.getElem?_reverse' (j:=3*F.length-1-i) (by rw [groupedCount];omega)] at ho
    exact ho
  have last : (lastCol F).val+1=columns F := by
    have := (columns_info F).1;change columns F-1+1=columns F;omega
  have even : (lastCol F).val%2=0 := by have := (columns_info F).2.2.2;omega
  have hr := relay_at_serpent F (lastCol F) i o (by simpa [serpent,even,last,final_order] using ho)
  change (relayId F (lastCol F) o).val=(columns F-1)*(3*F.length)+i at hr
  simp only [Function.comp_apply,hubRecord,fanHub,fanLink,Patch.map,denseSource_relay,denseSource_variable,
    fanAt,List.getElem?_map,hv,Option.map_some,Option.getD_some,keyAtOccurrence,relay_count,hr]
  cases e : (target F o).2 <;> simp [keyAtOccurrence F o,key,bucketKey,e] <;> omega

def complementAt (m r x : Nat) : HubRecord :=
  let base := 24*m+2*r+4*x
  ⟨true,.single ((base,false),(base+2,false))⟩

theorem var_records (F : Formula n) :
    ((List.finRange n).map (varHub F)).map (hubRecord F) =
      (List.range n).map (complementAt F.length (relayNames F).length) := by
  rw [List.map_map,mapRange _ _ (complementAt F.length (relayNames F).length)]
  · simp
  intro i x h
  have hi := List.getElem?_eq_some_iff.mp h |>.2
  have e := congrArg Fin.val hi
  simp at e
  simp [Function.comp_def,hubRecord,varHub,Base.variableLink,Patch.map,denseSource_variable,complementAt,e]

theorem spare_record (F : Formula n) :
    hubRecord F (spareHub F)=complementAt F.length (relayNames F).length n := by
  simp [hubRecord,spareHub,Base.spareLink,Patch.map,denseSource_spare,complementAt]

def columnsFor (s : List Nat) := if s.length%2=0 then s.length+1 else s.length

def numericHubs (m n : Nat) (ks order sched : List Nat) :=
  let c := columnsFor sched
  let r := c*(3*m)
  (List.range c).flatMap (fun j => numericSlab m j sched) ++ numericFans m c ks order ++
    (List.range n).map (complementAt m r) ++ [complementAt m r n]

theorem hub_records (F : Formula n) :
    (hubProgram F).map (hubRecord F) =
      numericHubs F.length n (keys F) ((grouped F).map occurrenceId) (schedule F) := by
  have slabs : ((List.finRange (columns F)).flatMap (bySlab F)).map (hubRecord F) =
      (List.range (columns F)).flatMap (fun j => numericSlab F.length j (schedule F)) := by
    simp only [List.map_flatMap,slab_records]
    change _ = ((List.range (columns F)).map (fun j => numericSlab F.length j (schedule F))).flatten
    simp only [List.flatMap_def]
    congr 1
    rw [mapRange _ _ (fun j => numericSlab F.length j (schedule F))]
    · simp
    intro i u h
    have e := congrArg Fin.val (List.getElem?_eq_some_iff.mp h |>.2)
    simp at e
    simp [e]
  simp only [hubProgram,List.map_append,slabs,fan_records,var_records,List.map_cons,List.map_nil,
    spare_record,numericHubs,relay_count]
  rfl

end DiceReduction.FormulaLayoutBit
