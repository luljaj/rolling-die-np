import DiceReduction.PlesnikSurface
import DiceReduction.PlesnikDiskEdges

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation PortGraphs

/-- Identify the numbered internal darts of a station template with the
ones actually installed at the rail index. The port names come from the
actual spine row. -/
structure StationPlacement {D J K : Type} {xs : List D} (t : Patch (Fin k) J K) (p : NamedDisk D xs) where
  width : xs.length=k
  seg : J → p.J
  unseg : p.J → J
  left : ∀ j, unseg (seg j)=j
  right : ∀ u, seg (unseg u)=u
  mates : ∀ j,p.patch.mate (seg j)=seg (t.mate j)
  rows : p.patch.rows=t.rows.map (List.map (Sum.elim
    (fun i : Fin k=>Sum.inl (xs.get (i.cast width.symm))) (fun j=>Sum.inr (seg j))))

def place_station [DecidableEq D] [DecidableEq J] [DecidableEq K] (xs : List D)
    (nd : xs.Nodup) (width : xs.length=k) (t : Patch (Fin k) J K) (h : Fills t (List.finRange k)) :
    StationPlacement t (bindPorts xs nd width t h) := by
  refine ⟨width,id,id,fun _=>rfl,fun _=>rfl,fun _=>rfl,?_⟩
  apply congrArg (fun f=>t.rows.map (List.map f))
  funext x
  cases x <;> rfl

def polygonSize (F : Formula n) (i : RailIndex F) :=
  ((formulaPage F true).block i).length + ((formulaPage F false).block i).length + 1

def polygonPlacement (F : Formula n) (i : RailIndex F) (ordinary : ∀ c,railAt F i≠.clause c) :
    StationPlacement (StationDisk.disk (polygonSize F i)) (railInternal F i) := by
  unfold railInternal
  dsimp only
  split
  next c eqv => exact False.elim (ordinary c eqv)
  all_goals exact place_station _ _ _ (StationDisk.disk _) _

def clausePlacement (F : Formula n) (i : RailIndex F) {c} (clause : railAt F i=.clause c) :
    StationPlacement splitClause.patch (railInternal F i) := by
  unfold railInternal
  dsimp only
  split
  · exact place_station _ _ _ splitClause.patch _
  all_goals rename_i eqv; rw [clause] at eqv; contradiction

private theorem placed_row {D J K} {xs : List D} {p : NamedDisk D xs} {t : Patch (Fin k) J K}
    (w : StationPlacement t p) {r} (mem : r∈t.rows) :
    r.map (Sum.elim (fun i : Fin k=>Sum.inl (xs.get (i.cast w.width.symm))) (fun j=>Sum.inr (w.seg j))) ∈ p.patch.rows := by
  rw [w.rows]
  exact List.mem_map.mpr ⟨r,mem,rfl⟩

private theorem recorded_tip {F : Formula n} (s : SpokeData F) (i : RailIndex F) (p : FormulaDart F)
    (a : ArmId F) (x y : (railInternal F i).J)
    (port : labelOld p=.inr (a,true)) (row : [.inl p,.inr x,.inr y]∈(railInternal F i).patch.rows) :
    s.spokes.first a=.inr ⟨i,x⟩ ∧ s.spokes.last a=.inr ⟨i,y⟩ := by
  apply s.stubs
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨i,fin_present i,List.mem_map.mpr ⟨_,row,?_⟩⟩
  change decodeStation [labelOld p,.inl (.inr ⟨i,x⟩),.inl (.inr ⟨i,y⟩)]=_
  rw [port]
  rfl

/-- For every split point, the two ends surviving spoke contraction are the
specific outgoing polygon side and the preceding side's opposite dart. -/
theorem polygon_stubs {F : Formula n} (s : SpokeData F) (i : RailIndex F)
    (ordinary : ∀ c,railAt F i≠.clause c) (j : Fin (polygonSize F i+1)) (a : ArmId F)
    (w := polygonPlacement F i ordinary)
    (site : labelOld ((portRow F i).get (j.cast w.width.symm))=.inr (a,true)) :
    s.spokes.first a=.inr ⟨i,w.seg (j,false)⟩ ∧
    s.spokes.last a=.inr ⟨i,w.seg (spinePrev j,true)⟩ := by
  apply recorded_tip s i _ a _ _ site
  apply placed_row w (r:=StationDisk.row j)
  exact List.mem_map.mpr ⟨j,fin_present j,rfl⟩

theorem surface_real_mate {F : Formula n} (s : SpokeData F) (d : RealDart F) :
    (surface s).mate (.inl d)=.inl (realMate d) :=
  congrArg Sum.inl (congrFun s.mates d)

theorem surface_segment_mate {F : Formula n} (s : SpokeData F) (i : RailIndex F) (x : (railInternal F i).J) :
    (surface s).mate (.inl (.inr ⟨i,x⟩))=.inl (.inr ⟨i,(railInternal F i).patch.mate x⟩) :=
  surface_real_mate s (.inr ⟨i,x⟩)

/-- A side between two consecutive split points pairs the first stub of
one installed hub with the last stub of the next in the final surface. -/
theorem polygon_joint {F : Formula n} (s : SpokeData F) (i : RailIndex F)
    (ordinary : ∀ c,railAt F i≠.clause c) (j : Fin (polygonSize F i+1)) (a b : ArmId F)
    (w := polygonPlacement F i ordinary)
    (src : labelOld ((portRow F i).get (j.cast w.width.symm))=.inr (a,true))
    (dst : labelOld ((portRow F i).get ((spineNext j).cast w.width.symm))=.inr (b,true)) :
    (surface s).mate (.inl (s.spokes.first a))=.inl (s.spokes.last b) := by
  have first := (polygon_stubs s i ordinary j a w src).1
  have last := (polygon_stubs s i ordinary (spineNext j) b w dst).2
  rw [first,last,prev_next,surface_segment_mate,w.mates]
  rfl

private theorem retained_body {F : Formula n} (s : SpokeData F) (i : RailIndex F) {r}
    (mem : r∈(railInternal F i).patch.rows) (ds : List (RealDart F))
    (record : decodeStation (signedRow i r)=.body ds) :
    ds.map Sum.inl ∈ (surface s).rings := by
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨ds,?_,rfl⟩
  rw [s.bodies]
  apply List.mem_filterMap.mpr
  refine ⟨.body ds, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,fin_present i,?_⟩),rfl⟩
  exact List.mem_map.mpr ⟨r,mem,record⟩

/-- Actual retained entrance or exit row of a polygon station. The same
formula covers consecutive endpoints when a station slot has no hub. -/
theorem polygon_body {F : Formula n} (s : SpokeData F) (i : RailIndex F)
    (ordinary : ∀ c,railAt F i≠.clause c) (j : Fin (polygonSize F i+1)) (d : RealDart F)
    (w := polygonPlacement F i ordinary)
    (port : labelOld ((portRow F i).get (j.cast w.width.symm))=.inl d) :
    [d,.inr ⟨i,w.seg (j,false)⟩,.inr ⟨i,w.seg (spinePrev j,true)⟩].map Sum.inl ∈ (surface s).rings := by
  have mem := placed_row w (r:=StationDisk.row j) (List.mem_map.mpr ⟨j,fin_present j,rfl⟩)
  apply retained_body s i mem
  change decodeStation [labelOld _,.inl (.inr ⟨i,_⟩),.inl (.inr ⟨i,_⟩)]=_
  rw [port]
  rfl

def clauseSocket (j : Fin 3) : Fin 5 := ⟨j.val+1,by omega⟩
def clauseFirst (j : Fin 3) : Fin 38 × Bool := (⟨35+j.val,by omega⟩,false)
def clauseLast (j : Fin 3) : Fin 38 × Bool := (⟨12*j.val,by omega⟩,true)

private theorem clause_tip_rows (j : Fin 3) :
    [.inl (clauseSocket j),.inr (clauseFirst j),.inr (clauseLast j)]∈splitClause.patch.rows := by
  have table : (List.finRange 3).all (fun j=>splitClause.patch.rows.any (fun r=>
      decide (r=[.inl (clauseSocket j),.inr (clauseFirst j),.inr (clauseLast j)])))=true := by decide
  obtain ⟨r,mem,eqv⟩ := List.any_eq_true.mp (List.all_eq_true.mp table j (fin_present j))
  exact of_decide_eq_true eqv ▸ mem

/-- The exact two internal edge IDs surviving at each of the three clause
bypasses, after installing the actual clause disk and contracting its spokes. -/
theorem clause_stubs {F : Formula n} (s : SpokeData F) (i : RailIndex F) {c}
    (clause : railAt F i=.clause c) (j : Fin 3) (a : ArmId F) (w := clausePlacement F i clause)
    (site : labelOld ((portRow F i).get ((clauseSocket j).cast w.width.symm))=.inr (a,true)) :
    s.spokes.first a=.inr ⟨i,w.seg (clauseFirst j)⟩ ∧ s.spokes.last a=.inr ⟨i,w.seg (clauseLast j)⟩ :=
  recorded_tip s i _ a _ _ site (placed_row w (clause_tip_rows j))

def clauseCell (v : Fin 24) := splitClause.patch.rows[v.val]?.getD []

private theorem cell_mem (v : Fin 24) : clauseCell v∈splitClause.patch.rows := by
  have lt : v.val<splitClause.patch.rows.length := Nat.lt_of_lt_of_le v.isLt (by decide)
  simpa only [clauseCell,List.getElem?_eq_getElem lt,Option.getD_some] using List.getElem_mem lt

private theorem cell_ports (v : Fin 24) {p : Fin 5} (mem : Sum.inl p∈clauseCell v) :
    p=0 ∨ p=4 := by
  let clean := fun d : Fin 5 ⊕ (Fin 38 × Bool) => match d with
    | .inl q => q==0 || q==4 | .inr _ => true
  have table : (List.finRange 24).all (fun v=>(clauseCell v).all clean)=true := by decide
  have ok := List.all_eq_true.mp (List.all_eq_true.mp table v (fin_present v)) _ mem
  simpa [clean] using ok

private theorem clause_names {F : Formula n} (i : RailIndex F) {c} (clause : railAt F i=.clause c)
    (w : StationPlacement splitClause.patch (railInternal F i)) {p : Fin 5} (body : p=0 ∨ p=4) :
    labelOld ((portRow F i).get (p.cast w.width.symm))=.inl (.inl (i,p != 0)) := by
  have top := congrArg List.length (page_block_values F true i)
  have bot := congrArg List.length (page_block_values F false i)
  simp [clause,stationArms] at top bot
  rcases body with rfl|rfl
  · rfl
  · change labelOld ((portRow F i)[4]'(by rw [w.width];decide))=_
    simp [portRow,Spine.station,bot,List.getElem_append_right,top,labelOld]

def clauseReal {F : Formula n} (i : RailIndex F) (w : StationPlacement splitClause.patch (railInternal F i)) :
    Fin 5 ⊕ (Fin 38 × Bool) → RealDart F
  | .inl p => .inl (i,p != 0)
  | .inr j => .inr ⟨i,w.seg j⟩

def placedDart {D J K} {xs : List D} {p : NamedDisk D xs} {t : Patch (Fin k) J K}
    (w : StationPlacement t p) : Fin k ⊕ J → D ⊕ p.J :=
  Sum.elim (fun j=>.inl (xs.get (j.cast w.width.symm))) (fun j=>.inr (w.seg j))

theorem clause_cell_record {F : Formula n} (i : RailIndex F) {c}
    (clause : railAt F i=.clause c) (v : Fin 24) (w := clausePlacement F i clause) :
    decodeStation (signedRow i ((clauseCell v).map (placedDart w)))=.body ((clauseCell v).map (clauseReal i w)) := by
  unfold placedDart
  have eqv : signedRow i ((clauseCell v).map (Sum.elim
      (fun p : Fin 5=>Sum.inl ((portRow F i).get (p.cast w.width.symm))) (fun j=>Sum.inr (w.seg j)))) =
      ((clauseCell v).map (clauseReal i w)).map Sum.inl := by
    simp only [signedRow,List.map_map]
    apply List.map_congr_left
    intro d mem
    cases d with
    | inl p => exact clause_names i clause w (cell_ports v mem)
    | inr j => rfl
  rw [eqv]
  generalize (clauseCell v).map (clauseReal i w)=ds
  cases ds <;> simp [decodeStation,List.filterMap_map,Function.comp_def]

theorem clause_body {F : Formula n} (s : SpokeData F) (i : RailIndex F) {c}
    (clause : railAt F i=.clause c) (v : Fin 24) (w := clausePlacement F i clause) :
    ((clauseCell v).map (clauseReal i w)).map Sum.inl ∈ (surface s).rings :=
  retained_body s i (placed_row w (cell_mem v)) _ (clause_cell_record i clause v w)

def bypassSource (j : Fin 3) : Fin 24 := ⟨8*j.val,by omega⟩
def bypassTarget (j : Fin 3) : Fin 24 := ⟨8*j.val+1,by omega⟩

private theorem bypass_ends (j : Fin 3) :
    .inr (splitClause.patch.mate (clauseLast j))∈clauseCell (bypassSource j) ∧
    .inr (splitClause.patch.mate (clauseFirst j))∈clauseCell (bypassTarget j) := by
  let has := fun (v : Fin 24) (d : Fin 5 ⊕ (Fin 38 × Bool))=>(clauseCell v).any (fun x=>decide (x=d))
  have ok : (List.finRange 3).all (fun j=>
    has (bypassSource j) (.inr (splitClause.patch.mate (clauseLast j))) &&
    has (bypassTarget j) (.inr (splitClause.patch.mate (clauseFirst j))))=true := by decide
  have mem {v d} (h : has v d=true) : d∈clauseCell v := by
    obtain ⟨x,m,hx⟩ := List.any_eq_true.mp h
    exact of_decide_eq_true hx ▸ m
  have hits := List.all_eq_true.mp ok j (fin_present j)
  simp only [Bool.and_eq_true] at hits
  obtain ⟨a,b⟩ := hits
  exact ⟨mem a,mem b⟩

/-- At clause level j, the mates of the two hub stubs land on the
retained clause vertices 8*j and 8*j+1 in the final surface. -/
theorem clause_bypass {F : Formula n} (s : SpokeData F) (i : RailIndex F) {c}
    (clause : railAt F i=.clause c) (j : Fin 3) (a : ArmId F) (w := clausePlacement F i clause)
    (site : labelOld ((portRow F i).get ((clauseSocket j).cast w.width.symm))=.inr (a,true)) :
    (surface s).mate (.inl (s.spokes.last a)) ∈ ((clauseCell (bypassSource j)).map (clauseReal i w)).map Sum.inl ∧
    (surface s).mate (.inl (s.spokes.first a)) ∈ ((clauseCell (bypassTarget j)).map (clauseReal i w)).map Sum.inl := by
  obtain ⟨first,last⟩ := clause_stubs s i clause j a w site
  have land (z : Fin 38 × Bool) (v : Fin 24) (hit : .inr (splitClause.patch.mate z)∈clauseCell v) :
      (surface s).mate (.inl (.inr ⟨i,w.seg z⟩)) ∈ ((clauseCell v).map (clauseReal i w)).map Sum.inl := by
    rw [surface_segment_mate,w.mates]
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,hit,rfl⟩,rfl⟩
  rw [first,last]
  exact ⟨land _ _ (bypass_ends j).1, land _ _ (bypass_ends j).2⟩

/-- Read a numbered top socket directly from the geometric station row. -/
theorem top_socket (F : Formula n) (i : RailIndex F) (a : Fin ((formulaPage F true).block i).length) :
    (portRow F i)[a.val+1]?=some (.topSite (((formulaPage F true).block i).get a)) := by
  have small := a.isLt
  simp [portRow,Spine.station,List.getElem?_append,List.getElem?_map,small,List.getElem?_eq_getElem]

/-- The bottom sockets are numbered in the opposite order to their directed slot. -/
theorem bottom_socket (F : Formula n) (i : RailIndex F) (a : Fin ((formulaPage F false).block i).length) :
    (portRow F i)[((formulaPage F true).block i).length+2+(((formulaPage F false).block i).length-1-a.val)]? =
      some (.bottomSite (((formulaPage F false).block i).get a)) := by
  let u := (formulaPage F true).block i
  let l := (formulaPage F false).block i
  let pre : List (FormulaDart F) := [.arrival i] ++ u.map .topSite ++ [.departure i]
  let rev := l.length-1-a.val
  have hlen : pre.length=u.length+2 := by simp [pre]
  have inside : a.val<l.length := a.isLt
  change (pre++l.reverse.map SpineDart.bottomSite)[u.length+2+rev]?=_
  rw [List.getElem?_append_right (by rw [hlen];omega),hlen,Nat.add_sub_cancel_left,List.getElem?_map]
  rw [List.getElem?_reverse' (j:=a.val) (by dsimp [rev];omega),List.getElem?_eq_getElem inside]
  rfl

/-- For any input clause, each of the three installed boundary ports has the
literal occurrence specified by that clause, and its two stubs are the mates
of darts on the source and target rows of that exact bypass. -/
theorem actual_clause_bypass (F : Formula n) (s : SpokeData F) (c : Fin F.length) (j : Fin 3) :
    let i := railIndex F (.clause c)
    let w := clausePlacement F i (railAt_index F (.clause c))
    ∃ a : SiteOn F true, a.val=.slab (firstCol F) (c,j) false ∧
      (surface s).mate (.inl (s.spokes.last (.inl a))) ∈ ((clauseCell (bypassSource j)).map (clauseReal i w)).map Sum.inl ∧
      (surface s).mate (.inl (s.spokes.first (.inl a))) ∈ ((clauseCell (bypassTarget j)).map (clauseReal i w)).map Sum.inl := by
  dsimp only
  let i := railIndex F (.clause c)
  have eqv := railAt_index F (.clause c)
  have names := page_block_values F true i
  change ((formulaPage F true).block i).map Subtype.val = stationArms F true (railAt F i) at names
  rw [show railAt F i=.clause c from eqv] at names
  simp only [stationArms,if_true] at names
  have len := congrArg List.length names
  simp only [List.length_map,List.length_finRange] at len
  let a := ((formulaPage F true).block i).get (j.cast len.symm)
  have val := congrArg (fun xs : List (Arm F)=>xs[j.val]?) names
  have small : j.val<((formulaPage F true).block i).length := by rw [len];exact j.isLt
  have id : a.val=.slab (firstCol F) (c,j) false := by
    simpa [a,List.getElem?_map,List.getElem?_eq_getElem,small,j.isLt] using val
  refine ⟨a,id,clause_bypass s i eqv j (.inl a) _ ?_⟩
  have socket := top_socket F i (j.cast len.symm)
  have width := (clausePlacement F i eqv).width
  have lt : j.val+1<(portRow F i).length := by rw [width];omega
  change (portRow F i)[j.val+1]?=some (.topSite a) at socket
  have hit : (portRow F i)[j.val+1]=.topSite a := Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans socket)
  change labelOld ((portRow F i)[j.val+1])=_
  rw [hit]
  rfl

end DiceReduction.Plesnik.Layout
