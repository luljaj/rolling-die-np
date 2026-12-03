import DiceReduction.PlesnikBodyRows
import DiceReduction.PlesnikSurfaceOrientation
import DiceReduction.PlesnikLineEdges
import DiceReduction.PlesnikProgramChains

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation SlotGraph Station PortGraphs

private theorem line_exit [DecidableEq V] (a : Station V) (b : Station W) (k) :
    (line a b k).exit=atTail k b.exit := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Sum.inr ih

theorem clause_base_slot (F : Formula n) (c : Fin F.length) (u : Fin 24) (b : Bool) (internal : u≠17) :
    let G := Base.base F.length (relayNames F).length n
    let src := (RailVertex.clause (F:=F) c u).emit
    G.enabled src b=ThreeOr.clauseStation.enabled u b ∧
    G.dest src b=(RailVertex.clause c (ThreeOr.clauseStation.dest u b)).emit := by
  let mid := line doubleStation (line Base.varPair Base.varPair n) (relayNames F).length
  have ne : atCell F.length c u ≠ (line ThreeOr.clauseStation mid F.length).exit := by
    rw [line_exit]
    intro eqv
    have h := congrArg (readLine F.length) eqv
    rw [read_cell,read_tail] at h
    contradiction
  have h := line_cell_slots ThreeOr.clauseStation mid F.length c u b
  refine ⟨h.1,?_⟩
  change (if atCell _ c u=(line ThreeOr.clauseStation mid F.length).exit then _ else _)=_
  rw [if_neg ne]
  exact h.2.trans (if_neg internal)

private def clauseInterior (u : Fin 24) (b : Bool) :=
  u != 17 && ThreeOr.clauseStation.enabled u b && (b || !(u==0 || u==8 || u==16))

private def containsEnd (v : Fin 24) (e : Fin 38) (incoming : Bool) :=
  (clauseCell v).any (fun d=>decide (d=.inr (e,incoming)))

private theorem contains_end {v : Fin 24} {e : Fin 38} {b : Bool} (h : containsEnd v e b=true) :
    .inr (e,b)∈clauseCell v := by
  obtain ⟨x,mem,eqv⟩ := List.any_eq_true.mp h
  exact of_decide_eq_true eqv ▸ mem

private theorem interior_darts {u : Fin 24} {b : Bool} (h : clauseInterior u b=true) :
    ∃ e : Fin 38, .inr (e,false)∈clauseCell u ∧ .inr (e,true)∈clauseCell (ThreeOr.clauseStation.dest u b) := by
  have tab : (List.finRange 24).all (fun u=>[false,true].all (fun b=> !(clauseInterior u b) ||
      (List.finRange 38).any (fun e=>containsEnd u e false && containsEnd (ThreeOr.clauseStation.dest u b) e true)))=true := by decide
  have choice := List.all_eq_true.mp (List.all_eq_true.mp tab u (fin_present u)) b (by cases b <;> simp)
  simp only [h,Bool.not_true,Bool.false_or] at choice
  obtain ⟨e,_,pair⟩ := List.any_eq_true.mp choice
  simp only [Bool.and_eq_true] at pair
  exact ⟨e,contains_end pair.1,contains_end pair.2⟩

/-- Every enabled internal clause slot except its three bypasses is already
a paired edge between the corresponding two retained rows on the full sphere. -/
theorem clause_internal_segment (F : Formula n) (c : Fin F.length) (u : Fin 24) (b : Bool)
    (live : ThreeOr.clauseStation.enabled u b=true) (internal : u≠17)
    (ordinary : b=true ∨ (u≠0 ∧ u≠8 ∧ u≠16)) :
    ∃ d∈railRow (.clause c u), realOut F d=true ∧
      realMate d∈railRow (.clause c (ThreeOr.clauseStation.dest u b)) := by
  let i := railIndex F (.clause c)
  let w := clausePlacement F i (railAt_index F (.clause c))
  have ok : clauseInterior u b=true := by
    rcases ordinary with rfl|⟨n0,n8,n16⟩
    · simp [clauseInterior,live,internal]
    · simp [clauseInterior,live,internal,n0,n8,n16]
  obtain ⟨e,he,ht⟩ := interior_darts ok
  refine ⟨.inr ⟨i,w.seg (e,false)⟩,List.mem_map.mpr ⟨_,he,rfl⟩,clause_out i (railAt_index F (.clause c)) _,?_⟩
  change Sum.inr (Sigma.mk i ((railInternal F i).patch.mate (w.seg (e,false))))∈
    railRow (.clause c (ThreeOr.clauseStation.dest u b))
  rw [w.mates]
  exact List.mem_map.mpr ⟨_,ht,rfl⟩

theorem clause_internal_arc (F : Formula n) (s : SpokeData F) (c : Fin F.length) (u : Fin 24) (b : Bool)
    (live : ThreeOr.clauseStation.enabled u b=true) (internal : u≠17)
    (ordinary : b=true ∨ (u≠0 ∧ u≠8 ∧ u≠16)) :
    ∃ d∈(railRow (.clause c u)).map Sum.inl,
      (surface s).mate d∈(railRow (.clause c (ThreeOr.clauseStation.dest u b))).map Sum.inl := by
  obtain ⟨d,src,_,dst⟩ := clause_internal_segment F c u b live internal ordinary
  exact ⟨.inl d,List.mem_map.mpr ⟨d,src,rfl⟩,surface_real_mate s d ▸ List.mem_map.mpr ⟨realMate d,dst,rfl⟩⟩

private def clauseSafe {F : Formula n} (t : Tag (Name F)) : Prop :=
  match t.1 with
  | .literal _ _ => t.2=false
  | _ => True

private def safeOp {F : Formula n} : SlotGraph.Patch (Name F) → Prop
  | .single (a,b) => clauseSafe a ∧ clauseSafe b
  | .crossing (a,b) (c,d) => (clauseSafe a ∧ clauseSafe b) ∧ (clauseSafe c ∧ clauseSafe d)

private theorem safe_span (F : Formula n) (j : Fin (columns F)) (o : Occurrence F) :
    clauseSafe (spanLink F j o).1 ∧ clauseSafe (spanLink F j o).2 := by
  constructor
  · by_cases eqv : j.val=0 <;> simp [spanLink,prior,eqv,clauseSafe]
  · trivial

private theorem safe_scheduled (F : Formula n) {h : ScheduledHub F} (mem : h∈hubProgram F) : safeOp h.op := by
  simp only [hubProgram,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_singleton] at mem
  rcases mem with ((⟨j,_,h⟩|⟨o,_,rfl⟩)|⟨x,_,rfl⟩)|rfl
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    cases p with
    | one a => exact safe_span F j a
    | pair a b =>
      cases eqv : (j.val%2==0) <;> simp only [slabHub,Packet.op,eqv,Bool.false_eq_true,if_false,if_true]
      · exact ⟨safe_span F j a,safe_span F j b⟩
      · exact ⟨safe_span F j a,(safe_span F j b).2,(safe_span F j b).1⟩
  all_goals exact ⟨True.intro,True.intro⟩

private theorem safe_slot {F : Formula n} (op : SlotGraph.Patch (Name F)) (member : op∈routedProgram F)
    (j : Fin (slotCount op+1)) : clauseSafe (patchSlots op j) := by
  rw [←hub_program_ops] at member
  obtain ⟨h,mem,eqv⟩ := List.mem_map.mp member
  have good : safeOp op := eqv ▸ safe_scheduled F mem
  cases op with
  | single a =>
    obtain ⟨u,v⟩ := a
    exact if z : j.val=0 then (by simpa [patchSlots,twoSlots,z] using good.1)
      else (by simpa [patchSlots,twoSlots,z] using good.2)
  | crossing a b =>
    obtain ⟨u,v⟩ := a
    obtain ⟨x,y⟩ := b
    rcases j with ⟨p,hp⟩
    match p with
    | 0 => exact good.1.1
    | 1 => exact good.2.2
    | 2 => exact good.1.2
    | _+3 => exact good.2.1

private theorem clause_away (F : Formula n) (c : Fin F.length) (u : Fin 24) (b : Bool)
    (ordinary : b=true ∨ (u≠0 ∧ u≠8 ∧ u≠16)) (op : SlotGraph.Patch (Name F))
    (member : op∈routedProgram F) (j : Fin (slotCount op+1)) :
    ((RailVertex.clause c u).emit,b)≠mappedSlot Base.vertex op j := by
  intro eqv
  have safe := safe_slot op member j
  have origin := congrArg (fun t=>readLine F.length t.1) eqv
  have bit := congrArg (Prod.snd (β:=Bool)) eqv
  unfold mappedSlot at bit origin
  simp only [RailVertex.emit,read_cell] at origin
  cases tag : patchSlots op j with
  | mk name which =>
    rw [tag] at bit origin safe
    cases name with
    | literal d l =>
      simp only [Base.vertex,read_cell,Sum.inl.injEq,Prod.mk.injEq] at origin
      change which=false at safe
      change b=which at bit
      rcases ordinary with yes|⟨n0,n8,n16⟩
      · rw [yes,safe] at bit;contradiction
      · have same : u=ThreeOr.site l := origin.2
        have cases' : l=0 ∨ l=1 ∨ l=2 := (by decide : ∀ z : Fin 3,z=0 ∨ z=1 ∨ z=2) l
        rcases cases' with rfl|rfl|rfl <;> first | exact n0 same | exact n8 same | exact n16 same
    | relay _ | «variable» _ _ | spare _ => simp [Base.vertex,read_tail] at origin

def originalNumber (F : Formula n) (v : RailVertex F) : Fin (numbering F).size :=
  (numbering F).encode ((routedGraph F).original v.emit)

private theorem encoded_slot (g : SlotGraph V) (num : Numbering V) (u v : V) (b : Bool)
    (live : g.enabled u b=true) (dst : g.dest u b=v) :
    (num.renumber g).enabled (num.encode u) b=true ∧
    (num.renumber g).dest (num.encode u) b=num.encode v := by
  simp [Numbering.renumber,num.left,live,dst]

set_option maxHeartbeats 2000000 in
/-- The same unpatched clause edge survives every scheduled patch and
is an enabled edge of the numbered graph used by the Hamiltonicity theorem. -/
theorem numbered_clause_arc (F : Formula n) (c : Fin F.length) (u : Fin 24) (b : Bool)
    (live : ThreeOr.clauseStation.enabled u b=true) (internal : u≠17)
    (ordinary : b=true ∨ (u≠0 ∧ u≠8 ∧ u≠16)) :
    let g := numberedGraph F
    g.enabled (originalNumber F (.clause c u)) b=true ∧
    g.dest (originalNumber F (.clause c u)) b=originalNumber F (.clause c (ThreeOr.clauseStation.dest u b)) := by
  let G := Base.base F.length (relayNames F).length n
  let v := (RailVertex.clause (F:=F) c u).emit
  have base := clause_base_slot F c u b internal
  have en := program_enabled G Base.vertex (routedProgram F) (v,b)
  have endpt := program_unchanged G Base.vertex (routedProgram F) (v,b) (clause_away F c u b ordinary)
  exact encoded_slot (routedGraph F).graph (numbering F) ((routedGraph F).original v)
    ((routedGraph F).original (RailVertex.clause c (ThreeOr.clauseStation.dest u b)).emit) b
    (en.trans (base.1.trans live)) (endpt.trans (congrArg (routedGraph F).original base.2))

end DiceReduction.Plesnik.Layout
