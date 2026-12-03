import DiceReduction.FormulaLayoutCounts
import DiceReduction.FormulaLayoutBitRouting

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation SlotGraph PortGraphs FormulaLayoutBit

private theorem railOrdinal_census (F : Formula n) :
    (railStations F).map (railOrdinal F)=List.range (railLast F+1) := by
  let m := F.length
  let r := (relayNames F).length
  have clauses : ((List.finRange m).map (Rail.clause (F:=F))).map (railOrdinal F)=List.range' 0 m := by
    apply List.ext_getElem
    · simp
    · intro i _ _; simp [railOrdinal]; rw [List.getElem_finRange]; rfl
  have relays : ((relayNames F).map (fun p => Rail.relay p.1 p.2)).map (railOrdinal F)=List.range' m r := by
    apply List.ext_getElem
    · simp [r]
    · intro j h _
      have hj : j<(relayNames F).length := by simpa using h
      have hh := congrArg Fin.val (relay_id_get F ⟨j,hj⟩)
      simpa [railOrdinal,m,hh,List.get_eq_getElem] using congrArg (m+·) hh
  have vars : ((buckets n).map (fun p => Rail.variable p.1 p.2)).map (railOrdinal F)=List.range' (m+r) (2*n) := by
    rw [List.range'_eq_map_range,←buckets_numbered,List.map_map,List.map_map]
    apply List.map_congr_left
    rintro ⟨x,b⟩ _
    cases b <;> simp [Function.comp_def,railOrdinal,bucketKey,key,m,r,Nat.add_assoc]
  have endcap : [railOrdinal F (.spare true),railOrdinal F (.spare false)]=List.range' (m+r+2*n) 2 := by
    simp [railOrdinal,m,r,List.range'_succ]
  unfold railStations
  rw [List.map_append,List.map_append,List.map_append,clauses,relays,vars]
  change _ ++ [railOrdinal F (.spare true),railOrdinal F (.spare false)]=_
  rw [endcap]
  simp [List.range_eq_range',railLast,m,r,List.range'_append_1,Nat.add_assoc]
  simpa using (List.range'_append_1 (s:=0) (m:=F.length) (n:=(relayNames F).length+(2*n+2)))

theorem railIndex_val (F : Formula n) (r : Rail F) : (railIndex F r).val=railOrdinal F r := by
  let i := railIndex F r
  have h := congrArg (fun xs : List Nat => xs[i.val]?) (railOrdinal_census F)
  have hi : i.val<(railStations F).length := by rw [rail_count]; exact i.isLt
  have eq : (railStations F)[i.val]'hi=r := railAt_index F r
  simpa [List.getElem?_map,List.getElem?_eq_getElem,hi,i.isLt,eq,i] using (Eq.symm h)

theorem railOrdinal_at (F : Formula n) (i : RailIndex F) : railOrdinal F (railAt F i)=i.val := by
  rw [←railIndex_val,railIndex_at]

private theorem source_coordinate (F : Formula n) (r : Rail F) (ord : ∀ c,r≠.clause c) (top : Bool) :
    F.length≤railOrdinal F r ∧ denseSource F (railSlot F top r ord).1 =
      24*F.length+2*(railOrdinal F r-F.length) := by
  cases r with
  | clause c => exact (ord c rfl).elim
  | relay j o => simp [railSlot,railOrdinal,denseSource_relay]; omega
  | «variable» x b => simp only [railSlot,railOrdinal,denseSource_variable]; omega
  | spare b => simp only [railSlot,railOrdinal,denseSource_spare]; omega

theorem ordinary_index_ge (F : Formula n) (i : RailIndex F) (ord : ∀ c,railAt F i≠.clause c) :
    F.length≤i.val := by simpa only [railOrdinal_at] using (source_coordinate F (railAt F i) ord true).1

theorem ordinary_source (F : Formula n) (i : RailIndex F) (ord : ∀ c,railAt F i≠.clause c) (top : Bool) :
    denseSource F (railSlot F top (railAt F i) ord).1=24*F.length+2*(i.val-F.length) := by
  simpa only [railOrdinal_at] using (source_coordinate F (railAt F i) ord top).2

end DiceReduction.Plesnik.Layout
