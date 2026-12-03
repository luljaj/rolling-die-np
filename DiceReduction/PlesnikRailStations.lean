import DiceReduction.PlesnikPages

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation

/-- The actual base spine stations, in the order used by Base.base.
The two signed doubles of each variable are separate stations. -/
inductive Rail (F : Formula n) where
  | clause (i : Fin F.length)
  | relay (j : Fin (columns F)) (o : Occurrence F)
  | variable (x : Fin n) (positive : Bool)
  | spare (positive : Bool)
deriving DecidableEq

def railStations (F : Formula n) : List (Rail F) :=
  (List.finRange F.length).map .clause ++ (relayNames F).map (fun p => .relay p.1 p.2) ++
  (buckets n).map (fun p => .variable p.1 p.2) ++ [.spare true,.spare false]

def firstCol (F : Formula n) : Fin (columns F) := ⟨0,(columns_info F).1⟩

def stationArms (F : Formula n) (top : Bool) : Rail F→List (Arm F)
  | .clause i => if top then (List.finRange 3).map (fun k => .slab (firstCol F) (i,k) false) else []
  | .relay j o =>
    if active top j then [.slab j o true] else
    if h : j.val+1<columns F then [.slab ⟨j.val+1,h⟩ o false] else [.fan o false]
  | .variable x b =>
    if top then [.var x b] else
      ((occurrences F).filter (fun o => decide (target F o=(x,b)))).map (fun o => .fan o true)
  | .spare b => if top then [.spare b] else []

def pendingWest (F : Formula n) (top : Bool) (k : Nat) : List (Arm F) :=
  if h : k<columns F then westWord top ⟨k,h⟩ else
  if top then [] else (grouped F).reverse.map (fun o => .fan o false)

private theorem next_west (F : Formula n) (j : Fin (columns F)) (h : j.val+1<columns F) :
    westOrder F ⟨j.val+1,h⟩ = serpent F j := by
  by_cases even : j.val%2=0
  · simp [westOrder,serpent,even,show (j.val+1)%2=1 by omega]
  · simp [westOrder,serpent,even,show (j.val+1)%2≠1 by omega]

private theorem last_east (F : Formula n) (j : Fin (columns F)) (h : ¬j.val+1<columns F) :
    serpent F j = (grouped F).reverse ∧ j.val%2=0 := by
  have k := j.isLt
  have odd := (columns_info F).2.2.2
  have last : j.val+1=columns F := by omega
  have even : j.val%2=0 := by omega
  simp [serpent,even,last,final_order]

private def relayAt (F : Formula n) (j : Fin (columns F)) :=
  (serpent F j).map (fun o => Rail.relay j o)

private theorem flat_single {A B} (f : A→B) (xs : List A) : xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs <;> simp [ *]

theorem relay_block (F : Formula n) (top : Bool) (j : Fin (columns F)) :
    (relayAt F j).flatMap (stationArms F top) = eastWord top j ++ pendingWest F top (j.val+1) := by
  by_cases next : j.val+1<columns F
  · have order := next_west F j next
    have succOdd : ((j.val+1)%2=0) ↔ ¬ j.val%2=0 := by omega
    cases top <;> by_cases even : j.val%2=0 <;>
      simp [relayAt,List.flatMap_map,Function.comp_def,stationArms,pendingWest,next,westWord,
          eastWord,active,even,succOdd,order,flat_single]
  · have last := last_east F j next
    cases top <;>
      simp only [relayAt,List.flatMap_map,Function.comp_def,stationArms,pendingWest,eastWord]
    all_goals simp [next,active,last.2,flat_single,last.1]

private theorem initial_block (F : Formula n) (top : Bool) :
    ((List.finRange F.length).map Rail.clause).flatMap (stationArms F top) = pendingWest F top 0 := by
  have pos := (columns_info F).1
  cases top <;>
    simp [pendingWest,pos,westWord,westOrder,active,orderAt,route,occurrences,List.map_flatMap,
      List.flatMap_map,Function.comp_def,stationArms,firstCol,List.map_map]

private def colPrefix (F : Formula n) (k : Nat) (bound : k≤columns F) : List (Fin (columns F)) :=
  (List.finRange k).map fun j => ⟨j.val,by have := j.isLt; omega⟩

private theorem prefix_add (F : Formula n) (k : Nat) (h : k+1≤columns F) :
    colPrefix F (k+1) h = colPrefix F k (by omega) ++ [⟨k,by omega⟩] := by
  unfold colPrefix
  rw [List.finRange_succ_last]
  simp [List.map_map,Function.comp_def]

private theorem rail_sweep (F : Formula n) (top : Bool) (k) (lim : k≤columns F) :
    pendingWest F top 0 ++ ((colPrefix F k lim).flatMap (relayAt F)).flatMap (stationArms F top) =
      ((colPrefix F k lim).flatMap fun j => (layer top j).word) ++ pendingWest F top k := by
  induction k with
  | zero => simp [colPrefix]
  | succ k ih =>
    rw [prefix_add,List.flatMap_append,List.flatMap_append,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [←List.append_assoc,ih (by omega),relay_block,layer_word]
    simp only [pendingWest,dif_pos (show k<columns F by omega),List.append_assoc]

private theorem relay_order (F : Formula n) :
    (relayNames F).map (fun p=>Rail.relay p.1 p.2) = (List.finRange (columns F)).flatMap (relayAt F) := by
  simp [relayNames,relayAt,List.map_flatMap,List.map_map,Function.comp_def]; rfl

private theorem tail_block (F : Formula n) (top : Bool) :
    pendingWest F top (columns F) ++
      (((buckets n).map (fun (p : Fin n × Bool)=>Rail.variable (F:=F) p.1 p.2) ++ [Rail.spare true,Rail.spare false]).flatMap (stationArms F top)) =
      (tailPage F top).word := by
  cases top with
  | false =>
    simp [pendingWest,stationArms,tailPage,fan_word,grouped,List.flatMap_map,List.map_flatMap,Function.comp_def]
  | true =>
    simp [pendingWest,stationArms,tailPage,Page.word,pages_word,varPage,sparePage,buckets,List.map_flatMap,
      List.flatMap_map,List.flatMap_assoc,List.map_map,Function.comp_def]

theorem station_order (F : Formula n) (top : Bool) :
    (railStations F).flatMap (stationArms F top) = (railPage F top).word := by
  have finished := rail_sweep F top (columns F) (Nat.le_refl _)
  have all : colPrefix F (columns F) (Nat.le_refl _) = List.finRange (columns F) := by
    simp [colPrefix]
  rw [all] at finished
  have rest := tail_block F top
  simp only [List.flatMap_append] at rest
  simp only [railStations,List.flatMap_append,initial_block,relay_order,railPage,Page.word,pages_word]
  rw [finished]
  simpa only [List.append_assoc] using congrArg (fun xs => (List.flatMap (fun j => (layer top j).word)
    (List.finRange (columns F))) ++ xs) rest

end DiceReduction.Plesnik.Layout