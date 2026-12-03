import DiceReduction.FormulaLayoutMachineEnds

namespace DiceReduction.FormulaLayoutBit.Machine
open Word Query Encoding Plesnik Plesnik.Layout Plesnik.PortGraphs

@[simp] theorem packList_nil : packList []=[] := rfl

theorem flatMapCongr {xs : List A} {f g : A→List B} (h : ∀ a ∈ xs, f a=g a) : xs.flatMap f=xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [h a (by simp),ih (fun a ha => h a (by simp [ha]))]

theorem packList_append (a b : List Nat) : packList (a++b)=packList a++packList b := by
  simp [packList,List.flatMap_append]

theorem flatMapPack (xs : List A) (f : A→List Nat) :
    (xs.flatMap fun a => packList (f a))=packList (xs.flatMap f) := by
  induction xs <;> simp [packList_append, *]

def sizeW (src : Word n) := (((clauses src).app (relays src)).app (repeatW 2 (variables src))).app (num 2)
def polyCountW (src : Word n) := ((relays src).app (repeatW 2 (variables src))).app (num 2)

theorem val_sizeW (src : Word n) (v : Args n) (hs : List HubRecord)
    (hv : src.eval v=packList (Machine.fields m r count hs)) :
    val (sizeW src) v=layoutStationCount m r count := by
  have hm : val (clauses src) v=m := val_header src v hs hv 1
  have hr : val (relays src) v=r := val_header src v hs hv 2
  have hn : val (variables src) v=count := val_header src v hs hv 3
  simp [sizeW,layoutStationCount,hm,hr,hn]

def clauseRowW (size i : Word n) (a : Nat) := writeList ((splitClause.rings[a]?).getD []) fun d =>
  if d.val<5 then spineW size i (d.val != 0) else clauseW i ((d.val-5)/2) ((d.val-5)%2==1)

@[simp] theorem eval_clauseRowW (size i : Word n) (a : Nat) (v : Args n) :
    (clauseRowW size i a).eval v=packList (rowFields (layoutClauseRow (val size v) (val i v) a)) := by
  simp only [clauseRowW,eval_writeList,layoutClauseRow,rowFields,List.flatMap_map,Function.comp_def]
  rw [← flatMapPack]
  apply flatMapCongr
  intro d hd
  split <;> simp [ *]

def polygonRowW (size i up dn : Word n) (d : Bool) :=
  let exit := up.app (num 1)
  let point := if d then exit else num 0
  let prev := if d then up else (up.app dn).app (num 1)
  ((spineW size i d).app (polygonW i exit point (boolW false))).app (polygonW i exit prev (boolW true))

@[simp] theorem eval_polygonRowW (size i up dn : Word n) (d : Bool) (v : Args n) :
    (polygonRowW size i up dn d).eval v=packList (rowFields (layoutPolygonRow (val size v) (val i v) (val up v) (val dn v) d)) := by
  cases d <;> simp [polygonRowW,layoutPolygonRow,rowFields,eval,packList_append,List.append_assoc]

def diskW (src k : Word n) (portCount : Nat) (rings : List (List Nat)) :=
  let convert := fun d => if d<portCount then boundaryW src k d else hubW k ((d-portCount)/2) ((d-portCount)%2==1)
  writeList rings fun row =>
    (topW src k).test (num 0) (writeList row convert) (writeList row.reverse convert)

private theorem eval_diskW (src k : Word n) (portCount : Nat) (rings : List (List Nat))
    (v : Args n) (hs : List HubRecord) (hv : src.eval v=packList (Machine.fields m r count hs)) (hk : val k v<hs.length) :
    (diskW src k portCount rings).eval v=packList (rowsFields (rings.map fun row =>
      (if hs[val k v].top then row.reverse else row).map fun d => if d<portCount then
        layoutBoundaryEnd m hs (val k v) hs[val k v] d else hubEndCode (val k v) ((d-portCount)/2) ((d-portCount)%2==1))) := by
  have ht := val_topW src k v hs hv hk
  simp only [diskW,eval_writeList,eval_test',ht,val_num,rowsFields,List.flatMap_map,Function.comp_def]
  rw [← flatMapPack]
  apply flatMapCongr
  intro row hr
  cases h : hs[val k v].top <;> simp only [Bool.toNat_false,Bool.toNat_true,if_true,if_false,Nat.one_ne_zero,Bool.false_eq_true,
    rowFields,List.flatMap_map,Function.comp_def]
  all_goals
    rw [← flatMapPack]
    apply flatMapCongr
    intro d hd
    split <;> simp [ *,eval_boundaryW _ _ _ _ _ hv hk]

def hubRowsW (src k : Word n) := (crossW src k).test (num 0)
  (diskW src k 4 (singleDisk.rings.map (List.map Fin.val)))
  (diskW src k 8 (crossDisk.rings.map (List.map Fin.val)))

theorem eval_hubRowsW (src k : Word n) (v : Args n) (hs : List HubRecord)
    (hv : src.eval v=packList (Machine.fields m r count hs)) (hk : val k v<hs.length) :
    (hubRowsW src k).eval v=packList (rowsFields (layoutHubRows m hs (val k v) hs[val k v])) := by
  simp only [hubRowsW,eval_test',val_crossW src k v hs hv hk,val_num,eval_diskW _ _ _ _ _ _ hv hk]
  cases hop : hs[val k v].op <;> simp [crossing,layoutHubRows,hop]

def numericW (src : Word n) :=
  let cls := range (clauses src) (writeList (List.range 24) (clauseRowW (sizeW src).wk z))
  let station := (clauses src).wk.app z
  let base := (repeatW 24 (clauses src).wk).app (repeatW 2 z)
  let up := sideCountW src.wk (num 0) (boolW true) base
  let dn := sideCountW src.wk (num 0) (boolW false) base
  let polys := range (polyCountW src) (writeList [false,true] (polygonRowW (sizeW src).wk station up dn))
  (cls.app polys).app (forHubs src (hubRowsW src.wk z))

theorem eval_numericW (src : Word n) (v : Args n) (hs : List HubRecord)
    (hv : src.eval v=packList (Machine.fields m r count hs)) :
    (numericW src).eval v=packList (rowsFields (numericRows m r count hs)) := by
  have hm : val (clauses src) v=m := val_header src v hs hv 1
  have hr : val (relays src) v=r := val_header src v hs hv 2
  have hn : val (variables src) v=count := val_header src v hs hv 3
  have sz := val_sizeW src v hs hv
  have hp : val (polyCountW src) v=r+2*count+2 := by simp [polyCountW,hr,hn]
  let base := (repeatW 24 (clauses src).wk).app (repeatW 2 z)
  have cnt (b : Bool) (j : Nat) :
      val (sideCountW src.wk (num 0) (boolW b) base) (cons (ones j) v)=sideCount hs b (24*m+2*j) := by
    have h := val_sideCountW src.wk (num 0) (boolW b) base (cons (ones j) v) hs (by simpa using hv) b (val_num ..)
    simpa [base,hm] using h
  have hub := eval_forHubs src (hubRowsW src.wk z) v hs hv (fun h k => packList (rowsFields (layoutHubRows m hs k h))) (by
    intro k hk
    simpa using eval_hubRowsW src.wk z (cons (ones k) v) hs (by simpa using hv) (by simpa using hk))
  change ((range _ _).eval v ++ (range _ _).eval v) ++ (forHubs src (hubRowsW src.wk z)).eval v=_
  rw [hub,eval_range,eval_range]
  change ((List.range (val (clauses src) v)).flatMap _ ++ (List.range (val (polyCountW src) v)).flatMap _) ++ _=_
  rw [hm,hp]
  simp only [eval_writeList,eval_clauseRowW,eval_polygonRowW,val_wk,val_z,sz,val_app,hm,cnt]
  dsimp only [base] at cnt
  simp [numericRows,rowsFields,List.flatMap_append,List.flatMap_assoc,List.flatMap_map,Function.comp_def,
    ← flatMapPack,packList_append,List.append_assoc,cnt]

def numericBits (x : Bits) := (numericW (.arg 0 : Word 1)).eval (fun _ => fieldBits x)

def numericTransduction : Cook.Complexity.Transduction numericBits :=
  fieldTransduction.seq (Word.transduction (numericW (.arg 0)))

theorem numericBits_encode (m r n : Nat) (hs : List HubRecord) :
    numericBits (encodeLayout m r n hs)=packList (rowsFields (numericRows m r n hs)) :=
  eval_numericW _ _ hs (fieldBits_encode m r n hs)

end DiceReduction.FormulaLayoutBit.Machine