import DiceReduction.FormulaLayoutGeometry
import DiceReduction.FormulaLayoutBoundary

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation PortGraphs SlotGraph FormulaLayoutBit

attribute [local irreducible] routedProgram hubProgram formulaSpokes hubPlacement hubPiece relayNames
set_option maxHeartbeats 1500000

private theorem diskRows (t : DiskData (q+1) e f) (top : Bool) (b : Nat→EndCode) (k : Nat) :
    (if top then t.patch.mirror else t.patch).rows.map (List.map (Sum.elim
        (fun i => b i.val) (fun (j,d) => hubEndCode k j.val d))) =
    (t.rings.map (List.map Fin.val)).map (fun row => (if top then row.reverse else row).map
      (fun d => if d<q+1 then b d else hubEndCode k ((d-(q+1))/2) ((d-(q+1))%2==1))) := by
  have decoded (v : Fin ((q+1)+2*e)) :
    Sum.elim (fun p : Fin (q+1) => b p.val) (fun (x : Fin e × Bool) => hubEndCode k x.1.val x.2)
        (DiskData.decodeDart v) =
      if v.val<q+1 then b v.val else hubEndCode k ((v.val-(q+1))/2) ((v.val-(q+1))%2==1) := by
    by_cases h : v.val<q+1 <;> simp [DiskData.decodeDart,h]
  cases top <;> simp only [Bool.false_eq_true,Bool.true_eq,if_true,if_false,Graph.Rotation.Patch.mirror,
    DiskData.patch,List.map_map,Function.comp_def,List.map_reverse,decoded]

private theorem placedRecords (op : SlotGraph.Patch V) (dense : V→Nat) (top : Bool)
    (m : Nat) (hs : List HubRecord) (k : Nat) :
    let h := HubRecord.mk top (op.map dense)
    (placedPatch top op).rows.map (List.map (Sum.elim
        (fun p => layoutBoundaryEnd m hs k h p.val) (fun (j,d) => hubEndCode k j.val d))) =
      layoutHubRows m hs k h := by
  cases op with
  | single u => exact diskRows singleDisk top _ k
  | crossing u v => exact diskRows crossDisk top _ k

/-- The numeric template preserves the cyclic order of every physical hub row,
including upper-page reflection and the two polarities of each internal arc. -/
theorem hub_row_from_boundary {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (hb : ∀ p,encodeEnd s (hubPortDart s h p) =
      layoutBoundaryEnd F.length (layoutRecords F) (hubToOp F h).val
        (hubRecord F (scheduledAt F (hubToOp F h))) p.val)
    (a : Fin (hubRowCount F h)) :
    (hubSurfaceRow s h a).map (encodeEnd s) =
      ((layoutHubRows F.length (layoutRecords F) (hubToOp F h).val
        (hubRecord F (scheduledAt F (hubToOp F h))))[a.val]?).getD [] := by
  let k := hubToOp F h
  let record := hubRecord F (scheduledAt F k)
  let top := hubIsTop F h
  let op := hubOp F h
  have recEq : record=HubRecord.mk top (op.map (denseSource F)) := by
    simp only [record,hubRecord,k,scheduledAt_op,hub_match_top]
    rfl
  let conv := Sum.elim (fun p : Fin (2*slotCount op+2) => layoutBoundaryEnd F.length (layoutRecords F) k.val record p.val)
    (fun (x : Fin (edgeCount op) × Bool) => hubEndCode k.val x.1.val x.2)
  have allRows : (placedPatch top op).rows.map (List.map conv) =
      layoutHubRows F.length (layoutRecords F) k.val record := by
    unfold conv
    rw [recEq]
    exact placedRecords op (denseSource F) top _ _ _
  let pl := hubPlacement s h
  let base := hubBindOrder h (hubRing F s.spokes h)
  let snap := Sum.elim (fun i : TemplateBase op => Sum.inl (base.get (i.cast pl.width.symm)))
      (fun x : Fin (edgeCount op) × Bool => Sum.inr (pl.seg x))
  have ht : a.val<(placedPatch top op).rows.length := by rw [placedPatch_rows_length];exact a.isLt
  have hr : a.val<(hubPiece s h).patch.rows.length := by rw [hubPiece_rows_length];exact a.isLt
  have sel : (hubPiece s h).patch.rows[a.val] =
      (placedPatch top op).rows[a.val].map snap := by
    have e := congrArg (fun rs => rs[a.val]?) pl.rows
    change (hubPiece s h).patch.rows[a.val]?=((placedPatch top op).rows.map (List.map snap))[a.val]? at e
    rw [List.getElem?_map,List.getElem?_eq_getElem ht,List.getElem?_eq_getElem hr] at e
    exact Option.some.inj e
  have vals : (encodeEnd s ∘ (attach h ∘ snap))=conv := by
    funext x
    cases x with
    | inl p => exact hb p
    | inr x => exact encode_hub_end s h x.1 x.2
  change (((hubPiece s h).patch.rows[a.val].map (attach h)).map (encodeEnd s)) =
      ((layoutHubRows F.length (layoutRecords F) k.val record)[a.val]?).getD []
  rw [sel,←allRows,List.getElem?_map,List.getElem?_eq_getElem ht]
  simp only [Option.map_some,Option.getD_some,List.map_map]
  rw [vals]
  rfl

theorem coded_hub_from_boundary (F : Formula n)
    (hb : ∀ (h : HubIndex F) p,encodeEnd (formulaSpokes F) (hubPortDart (formulaSpokes F) h p) =
      layoutBoundaryEnd F.length (layoutRecords F) (hubToOp F h).val
        (hubRecord F (scheduledAt F (hubToOp F h))) p.val)
    (h : HubIndex F) (a : Fin (hubRowCount F h)) :
    codedSurfaceRow F (.hub h a) =
      ((layoutHubRows F.length (layoutRecords F) (hubToOp F h).val
        (hubRecord F (scheduledAt F (hubToOp F h))))[a.val]?).getD [] :=
  hub_row_from_boundary (formulaSpokes F) h (hb h) a

theorem coded_hub_row (F : Formula n) (h : HubIndex F) (a : Fin (hubRowCount F h)) :
    codedSurfaceRow F (.hub h a) =
      ((layoutHubRows F.length (layoutRecords F) (hubToOp F h).val
        (hubRecord F (scheduledAt F (hubToOp F h))))[a.val]?).getD [] :=
  coded_hub_from_boundary F (encode_hub_boundary F (formulaSpokes F)) h a

end DiceReduction.Plesnik.Layout
