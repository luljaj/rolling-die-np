import DiceReduction.FormulaLayoutOrdinals
import DiceReduction.FormulaLayoutMachine

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation PortGraphs SlotGraph FormulaLayoutBit

attribute [local irreducible] routedProgram hubProgram railLast formulaSpokes relayNames numbering
set_option maxHeartbeats 1000000

private abbrev records (F : Formula n) := (hubProgram F).map (hubRecord F)

def codedSurfaceRow (F : Formula n) (v : SurfaceVertex F) :=
  (surfaceRow (formulaSpokes F) v).map (encodeEnd (formulaSpokes F))

def clauseRows (size count : Nat) :=
  (List.range count).flatMap fun i => (List.range 24).map (layoutClauseRow size i)

def polygonRows (m size count : Nat) (hs : List HubRecord) :=
  (List.range count).flatMap fun j => [false,true].map (layoutPolygonRow size (m+j)
    (sideCount hs true (24*m+2*j)) (sideCount hs false (24*m+2*j)))

def scheduledRows (m : Nat) (hs : List HubRecord) := hs.zipIdx.flatMap fun (h,k) => layoutHubRows m hs k h

theorem numericRows_eq (m r n : Nat) (hs : List HubRecord) :
    numericRows m r n hs=clauseRows (layoutStationCount m r n) m ++
      polygonRows m (layoutStationCount m r n) (r+2*n+2) hs ++ scheduledRows m hs := rfl

private theorem length_uniform (xs : List A) (f : A→List B) (c : Nat) (hc : ∀ a∈xs, (f a).length=c) :
    (xs.flatMap f).length=c*xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    rw [hc a (by simp),ih (fun a ha => hc a (by simp [ha])),Nat.add_comm]

private theorem get_block (xs : List A) (f : A→List B) (i j : Nat) (hi : i<xs.length) (hj : j<(f xs[i]).length) :
    (xs.flatMap f)[((xs.take i).flatMap f).length+j]?=(f xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => simpa using (List.getElem?_append_left (l₁:=f a) (l₂:=xs.flatMap f) hj)
    | succ i =>
      have h := ih i (by simpa using hi) (by simpa using hj)
      simp only [List.take_succ_cons,List.flatMap_cons,List.length_append,List.getElem_cons_succ]
      rw [List.getElem?_append_right (by omega : (f a).length≤(f a).length+((xs.take i).flatMap f).length+j)]
      simpa [Nat.add_assoc,Nat.add_sub_cancel_left] using h

private theorem get_range (f : Nat→List A) (c count i j : Nat) (hc : ∀ i,(f i).length=c)
    (hi : i<count) (hj : j<c) : ((List.range count).flatMap f)[c*i+j]?=(f i)[j]? := by
  have h := get_block (List.range count) f i j (by simpa using hi) (by simpa [hc] using hj)
  rw [length_uniform _ _ c (fun a _ => hc a)] at h
  simpa [Nat.min_eq_left (Nat.le_of_lt hi)] using h

@[simp] theorem clauseRows_length (size count : Nat) : (clauseRows size count).length=24*count := by
  simpa [clauseRows] using length_uniform (List.range count) (fun i => (List.range 24).map (layoutClauseRow size i)) 24 (by simp)

@[simp] theorem polygonRows_length (m size count : Nat) (hs : List HubRecord) :
    (polygonRows m size count hs).length=2*count := by
  unfold polygonRows
  rw [length_uniform _ _ 2 (by simp),List.length_range]

theorem clauseRows_at (size m : Nat) (c : Fin m) (a : Fin 24) :
    (clauseRows size m)[24*c.val+a.val]?=some (layoutClauseRow size c.val a.val) := by
  rw [clauseRows,get_range _ 24 _ _ _ (by simp) c.isLt a.isLt]
  simp [a.isLt]

theorem polygonRows_at (m size cnt : Nat) (hs : List HubRecord) (j : Nat) (hj : j<cnt) (a : Fin 2) :
    (polygonRows m size cnt hs)[2*j+a.val]?=some (layoutPolygonRow size (m+j)
      (sideCount hs true (24*m+2*j)) (sideCount hs false (24*m+2*j)) (a.val%2==1)) := by
  rw [polygonRows,get_range _ 2 _ _ _ (by simp) hj a.isLt]
  rcases a with ⟨a,ha⟩
  match a with
  | 0 | 1 => rfl
  | a+2 => omega

private theorem hubLen (m : Nat) (hs : List HubRecord) (k : Nat) (h : HubRecord) :
    (layoutHubRows m hs k h).length=Numbering.added h.op := by
  cases ho : h.op <;> simp only [layoutHubRows,ho,List.length_map] <;> rfl

private theorem added_map (f : A→B) (op : Patch A) : Numbering.added (op.map f)=Numbering.added op := by cases op <;> rfl

private theorem addedRecords (F : Formula n) :
    ((records F).map (fun h => Numbering.added h.op))=(routedProgram F).map Numbering.added := by
  have eq := congrArg (List.map Numbering.added) (layout_ops F)
  simpa only [List.map_map,Function.comp_def,added_map] using eq

private theorem blockLengths (m : Nat) (hs : List HubRecord) :
    (hs.zipIdx.map (fun (h,k) => (layoutHubRows m hs k h).length))=hs.map (fun h => Numbering.added h.op) := by
  simp only [hubLen]
  simpa only [List.map_map,Function.comp_def] using congrArg (List.map fun h => Numbering.added h.op) (List.zipIdx_map_fst 0 hs)

theorem scheduledRows_length (F : Formula n) :
    (scheduledRows F.length (records F)).length=((routedProgram F).map Numbering.added).sum := by
  rw [scheduledRows,List.length_flatMap,blockLengths,addedRecords]

theorem scheduledRows_at (F : Formula n) (h : HubIndex F) (a : Fin (hubRowCount F h)) :
    let k := hubToOp F h
    (scheduledRows F.length (records F))[(((routedProgram F).take k.val).map Numbering.added).sum+a.val]? =
      (layoutHubRows F.length (records F) k.val (hubRecord F (scheduledAt F k)))[a.val]? := by
  dsimp only
  let k := hubToOp F h
  let hs := records F
  let f := fun (p : HubRecord × Nat) => layoutHubRows F.length hs p.2 p.1
  have hk : k.val<hs.zipIdx.length := by simp [hs,hubProgram_length,k.isLt]
  have recEq : hs.zipIdx[k.val]=(hubRecord F (scheduledAt F k),k.val) := by simp [hs,scheduledAt]
  have hj : a.val<(f hs.zipIdx[k.val]).length := by
    rw [recEq]
    change _<(layoutHubRows _ _ _ _).length
    rw [hubLen]
    change _<Numbering.added (((scheduledAt F k).op).map _)
    rw [added_map,scheduledAt_op,← rowCount_eq_added]
    exact a.isLt
  have eq := get_block hs.zipIdx f k.val a.val hk hj
  have pref : ((hs.zipIdx.take k.val).flatMap f).length=(((routedProgram F).take k.val).map Numbering.added).sum := by
    rw [List.length_flatMap,List.map_take,List.map_take]
    change ((hs.zipIdx.map (fun (h,k) => (layoutHubRows F.length hs k h).length)).take k.val).sum=_
    rw [blockLengths,addedRecords]
  rw [pref,recEq] at eq
  exact eq

theorem numericRows_length (F : Formula n) :
    (numericRows F.length (relayNames F).length n (records F)).length=(numbering F).size := by
  rw [numericRows_eq,List.length_append,List.length_append,clauseRows_length,polygonRows_length,scheduledRows_length,exact_size]
  omega

theorem recordRows_length (F : Formula n) (h : HubIndex F) :
    (layoutHubRows F.length (records F) (hubToOp F h).val (hubRecord F (scheduledAt F (hubToOp F h)))).length=
      hubRowCount F h := by
  rw [hubLen]
  change Numbering.added (((scheduledAt F (hubToOp F h)).op).map _)=_
  rw [added_map,scheduledAt_op,← rowCount_eq_added]
  rfl

def ordinaryRail {F : Formula n} : RailVertex F → Prop
  | .clause _ _ => False
  | _ => True

def layoutPolygonAt (F : Formula n) (v : RailVertex F) :=
  let x := denseRailVertex F v
  let j := (x-24*F.length)/2
  let center := 24*F.length+2*j
  layoutPolygonRow (layoutStationCount F.length (relayNames F).length n) (F.length+j)
    (sideCount (records F) true center) (sideCount (records F) false center) (x%2==1)

theorem numericRows_of_local (F : Formula n)
    (clause : ∀ (c : Fin F.length) (a : Fin 24), codedSurfaceRow F (.rail (.clause c a))=
      layoutClauseRow (layoutStationCount F.length (relayNames F).length n) c.val a.val)
    (poly : ∀ (v : RailVertex F), ordinaryRail v → codedSurfaceRow F (.rail v)=layoutPolygonAt F v)
    (hub : ∀ (h : HubIndex F) (a : Fin (hubRowCount F h)), codedSurfaceRow F (.hub h a)=
      ((layoutHubRows F.length (records F) (hubToOp F h).val (hubRecord F (scheduledAt F (hubToOp F h))))[a.val]?).getD []) :
    numericRows F.length (relayNames F).length n (records F)=physicalRows F := by
  let rs := numericRows F.length (relayNames F).length n (records F)
  let sz := layoutStationCount F.length (relayNames F).length n
  let cn := (relayNames F).length+2*n+2
  let cls := clauseRows sz F.length
  let ps := polygonRows F.length sz cn (records F)
  let hs := scheduledRows F.length (records F)
  have split : rs=(cls++ps)++hs := rfl
  have clen : cls.length=24*F.length := clauseRows_length .. 
  have plen : ps.length=2*cn := polygonRows_length .. 
  have atPoly (v : RailVertex F) (hp : ordinaryRail v) (lower : 24*F.length≤denseRailVertex F v) :
      rs[(surfaceToFin F (routedProgram_mapped_separated F) (.rail v)).val]?=some (codedSurfaceRow F (.rail v)) := by
    let x := denseRailVertex F v
    let j := (x-24*F.length)/2
    let a : Fin 2 := ⟨x%2,by omega⟩
    have upper : x<24*F.length+2*cn := by
      have hb := ((Numbering.baseNumbering F.length (relayNames F).length n).encode v.emit).isLt
      change x<_ at hb
      rw [Numbering.base_size] at hb
      dsimp [cn];omega
    have lower' : 24*F.length≤x := lower
    have hj : j<cn := by dsimp [j];omega
    have offset : 2*j+a.val=x-24*F.length := by dsimp [j,a];omega
    rw [split,surfaceToFin_base_val]
    change ((cls++ps)++hs)[x]?=_
    rw [List.getElem?_append_left (by rw [List.length_append,clen,plen];exact upper),
      List.getElem?_append_right (clen ▸ lower'),clen,← offset,poly v hp]
    have eq := polygonRows_at F.length sz cn (records F) j hj a
    simpa [ps,layoutPolygonAt,sz,x,j,a] using eq
  have atVertex (v : SurfaceVertex F) :
      rs[(surfaceToFin F (routedProgram_mapped_separated F) v).val]?=some (codedSurfaceRow F v) := by
    cases v with
    | rail v =>
      cases v with
      | clause c a =>
        rw [surfaceToFin_base_val]
        change rs[denseRailVertex F (.clause c a)]?=_
        rw [denseRailVertex_clause,split,clause]
        have hc : 24*c.val+a.val<cls.length := by rw [clen];have := c.isLt;have := a.isLt;omega
        rw [List.getElem?_append_left (by rw [List.length_append];omega),List.getElem?_append_left hc]
        exact clauseRows_at sz _ c a
      | relay j o a =>
        apply atPoly (.relay j o a) trivial
        rw [denseRailVertex_relay];omega
      | «variable» x b a =>
        apply atPoly (.variable x b a) trivial
        rw [denseRailVertex_variable];omega
      | spare b a =>
        apply atPoly (.spare b a) trivial
        rw [denseRailVertex_spare];omega
    | hub h a =>
      let k := hubToOp F h
      let off := (((routedProgram F).take k.val).map Numbering.added).sum+a.val
      have index : (surfaceToFin F (routedProgram_mapped_separated F) (.hub h a)).val=(cls++ps).length+off := by
        rw [surfaceToFin_hub_val,List.length_append,clen,plen];dsimp [cn,off,k];omega
      rw [split,index,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      have atH := scheduledRows_at F h a
      change hs[off]?=_ at atH
      rw [atH,hub]
      have valid : a.val<(layoutHubRows F.length (records F) k.val (hubRecord F (scheduledAt F k))).length := by
        rw [recordRows_length];exact a.isLt
      rw [List.getElem?_eq_getElem valid]
      rfl
  change rs=_
  apply List.ext_getElem
  · simpa [physicalRows,rs] using numericRows_length F
  · intro i hi hj
    have hsize : i<(numbering F).size := by simpa [physicalRows] using hj
    let j : Fin (numbering F).size := ⟨i,hsize⟩
    have hv := atVertex (finToSurface F (routedProgram_mapped_separated F) j)
    rw [surfaceToFin_finToSurface,List.getElem?_eq_getElem hi] at hv
    simpa [physicalRows,surfaceRowFin,codedSurfaceRow,j] using Option.some.inj hv

end DiceReduction.Plesnik.Layout
