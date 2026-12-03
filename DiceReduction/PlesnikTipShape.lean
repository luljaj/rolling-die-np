import DiceReduction.PlesnikStationMap

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation

def siteDart : SpineDart n A B → Bool
  | .topSite _ | .bottomSite _ => true | _ => false

private def siteFlag (flag : D→Bool) : D⊕J→Bool
  | .inl d=>flag d | .inr _=>false

/-- Each rail patch has ordinary vertex rows and trivalent split points.
At every split point the first dart is its spoke and the remaining two
are internal segments of the original slot. -/
def TipShape (flag : D→Bool) (row : List (D⊕J)) : Prop :=
  (∀ d∈row,siteFlag flag d=false) ∨
    ∃ p a b, row=[.inl p,.inr a,.inr b] ∧ flag p=true

private def shapeB (flag : D→Bool) (row : List (D⊕J)) : Bool :=
  row.all (fun d=> !(siteFlag flag d)) ||
    match row with | [.inl p,.inr _,.inr _] => flag p | _ => false

private theorem shape_sound (flag : D→Bool) (row : List (D⊕J)) (h : shapeB flag row=true) :
    TipShape flag row := by
  unfold shapeB at h
  rcases Bool.or_eq_true_iff.mp h with left|right
  · exact Or.inl (fun d hd=>by simpa using List.all_eq_true.mp left d hd)
  · right
    split at right
    · exact ⟨_,_,_,rfl,right⟩
    · contradiction

private theorem bound_shape {D J K} [DecidableEq D] [DecidableEq J] [DecidableEq K] (xs : List D) (nd : xs.Nodup)
    (size : xs.length=k) (P : Patch (Fin k) J K) (h : Fills P (List.finRange k)) (f : D→Bool)
    (each : ∀ r∈P.rows,TipShape (fun i : Fin k=>f (xs[i.val]'(by rw [size]; exact i.isLt))) r) :
    ∀ r∈(bindPorts xs nd size P h).patch.rows,TipShape f r := by
  intro r hr
  obtain ⟨old,mem,rfl⟩ := List.mem_map.mp hr
  rcases each old mem with original|⟨i,a,b,rfl,yes⟩
  · left
    intro d hd
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hd
    cases y with | inl i => exact original _ hy | inr j => rfl
  · exact Or.inr ⟨_,_,_,rfl,yes⟩

private theorem polygon_shape {n} (f : Fin (n+1)→Bool) :
    ∀ r∈(StationDisk.disk n).rows, TipShape f r := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  by_cases yes : f i=true
  · exact Or.inr ⟨_,_,_,rfl,yes⟩
  · left; simp [StationDisk.row,StationDisk.ends,siteFlag,yes]

private def clauseSites (i : Fin 5) := i.val != 0 && i.val != 4

set_option maxHeartbeats 0 in
private theorem clause_shapes : ∀ r∈PortGraphs.splitClause.patch.rows,TipShape clauseSites r := by
  have ok : PortGraphs.splitClause.patch.rows.all (shapeB clauseSites)=true := by decide
  exact fun r hr=>shape_sound _ _ (List.all_eq_true.mp ok r hr)

theorem station_tip_shape (F : Formula n) (i : RailIndex F) :
    ∀ r∈(railInternal F i).patch.rows,TipShape siteDart r := by
  unfold railInternal
  split
  next c hc =>
    apply bound_shape
    have top := congrArg List.length (page_block_values F true i)
    have bot := congrArg List.length (page_block_values F false i)
    simp [hc,stationArms] at top bot
    have flags : (portRow F i).map siteDart=[false,true,true,true,false] := by
      simp [portRow,Spine.station,List.map_map,Function.comp_def,siteDart,List.map_const',top,bot]
    have pick {k : Nat} (h : k<(portRow F i).length) (h5 : k<5) :
        siteDart ((portRow F i)[k])=clauseSites ⟨k,h5⟩ := by
      have hit := congrArg (fun xs : List Bool=>xs[k]?) flags
      dsimp only at hit
      rw [List.getElem?_map,List.getElem?_eq_getElem h] at hit
      have rule : ∀ j : Fin 5, ([false,true,true,true,false] : List Bool)[j.val]?=some (clauseSites j) := by decide
      rw [rule ⟨k,h5⟩] at hit
      exact Option.some.inj hit
    have eq : (fun j : Fin 5=>siteDart ((portRow F i)[j.val]'(by
      have len := congrArg List.length flags; simp at len; omega)))=clauseSites :=
      funext fun j=>pick _ j.isLt
    rw [eq]
    exact clause_shapes
  all_goals apply bound_shape; exact polygon_shape _

end DiceReduction.Plesnik.Layout

