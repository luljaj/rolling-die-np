import DiceReduction.PlesnikBodyRows
import DiceReduction.PlesnikClauseArrows
import DiceReduction.PlesnikCubicBase

namespace DiceReduction.Plesnik.Station
open Graph

/-- Enter each station at the first endpoint and follow the outgoing edge of
its last endpoint to the next one. The final station continues at `finish`. -/
def Follows (dest : V→V) (enter : V) : List (V×V) → V → Prop
  | [],finish => enter=finish
  | (a,b)::xs,finish => enter=a ∧ Follows dest (dest b) xs finish

private theorem follows_join {D : V→V} {xs ys : List (V×V)} (start mid finish : V)
    (a : Follows D start xs mid) (b : Follows D mid ys finish) :
    Follows D start (xs++ys) finish := by
  induction xs generalizing start with
  | nil => exact (show start=mid from a) ▸ b
  | cons head xs ih => exact ⟨a.1,ih _ a.2⟩

def endpoints (f : V→W) (p : V×V) : W×W := (f p.1,f p.2)

/-- The spine of an open station with an arbitrary continuation for its exit.
Quantification over the surrounding graph permits use beneath any append. -/
def SpineOf [DecidableEq V] (g : Station V) (xs : List (V×V)) :=
  ∀ (W : Type) (f : V→W) (D : W→W) (finish : W),
    (∀ v, D (f v) = if v=g.exit then finish else f (g.dest v false)) →
    Follows D (f g.entry) (xs.map (endpoints f)) finish

theorem spine_leaf [DecidableEq V] (g : Station V) : SpineOf g [(g.entry,g.exit)] := by
  intro W f D finish law
  exact ⟨rfl,by simpa using law g.exit⟩

def appendSpine (xs : List (V×V)) (ys : List (W×W)) :=
  xs.map (endpoints (Sum.inl (β:=W))) ++ ys.map (endpoints (Sum.inr (α:=V)))

theorem spine_append [DecidableEq V] [DecidableEq W] (a : Station V) (b : Station W)
    {xs ys} (left : SpineOf a xs) (right : SpineOf b ys) : SpineOf (a.append b) (appendSpine xs ys) := by
  intro Z f D finish law
  have l := left _ (fun v=>f (.inl v)) D (f (.inr b.entry)) (by
    intro v
    have step := law (.inl v)
    by_cases eqv : v=a.exit <;> simpa [append,eqv] using step)
  have r := right _ (fun v=>f (.inr v)) D finish (by
    intro v
    have step := law (.inr v)
    by_cases eqv : v=b.exit <;> simpa [append,eqv] using step)
  simp only [appendSpine,List.map_append,List.map_map]
  exact follows_join _ _ _ l r

def lineSpine (xs : List (V×V)) (ys : List (W×W)) (k : Nat) :=
  ((List.finRange k).flatMap (fun i=>xs.map (endpoints (atCell (W:=W) k i)))) ++
  ys.map (endpoints (atTail (V:=V) k))

theorem spine_line [DecidableEq V] [DecidableEq W] (a : Station V) (b : Station W) {xs ys}
    (left : SpineOf a xs) (right : SpineOf b ys) (k : Nat) : SpineOf (line a b k) (lineSpine xs ys k) := by
  induction k with
  | zero =>
    have ident : lineSpine xs ys 0=ys := by
      simp only [lineSpine,List.finRange_zero,List.flatMap_nil,List.nil_append]
      exact List.map_id ..
    rw [ident];exact right
  | succ k ih =>
    have piece := spine_append a (line a b k) left ih
    have eqv : lineSpine xs ys (k+1)=appendSpine xs (lineSpine xs ys k) := by
      simp only [lineSpine,appendSpine,List.finRange_succ,List.flatMap_cons,List.flatMap_map,
        List.map_append,List.map_flatMap,List.map_map,List.append_assoc]
      rfl
    rw [eqv]
    exact piece

theorem follows_next {D : V→V} (xs : List (V×V)) (start finish : V)
    (path : Follows D start xs finish) (i : Fin xs.length) :
    D (xs.get i).2=(((xs[i.val+1]?).map Prod.fst).getD finish) := by
  induction xs generalizing start with
  | nil => exact Fin.elim0 i
  | cons p ps ih =>
    refine Fin.cases ?_ (fun j=>ih _ path.2 j) i
    cases ps with
    | nil => exact path.2
    | cons q qs => exact path.2.1

theorem follows_first {D : V→V} {ps : List (V×V)} {start finish : V}
    (path : Follows D start (p::ps) finish) : start=p.1 := path.1

end DiceReduction.Plesnik.Station

namespace DiceReduction.Plesnik.Layout
open Station Graph Graph.Rotation

def railEnds {F : Formula n} : Rail F → RailVertex F × RailVertex F
  | .clause c => (.clause c 0,.clause c 17)
  | .relay j o => (.relay j o 0,.relay j o 1)
  | .variable x b => (.variable x b 0,.variable x b 1)
  | .spare b => (.spare b 0,.spare b 1)

private def sequenceStation (m r n : Nat) :=
  line ThreeOr.clauseStation (line doubleStation (line Base.varPair Base.varPair n) r) m

private def sequenceSpine (m r n : Nat) : List (Base.Vertex m r n × Base.Vertex m r n) :=
  let double : List (Fin 2×Fin 2) := [(0,1)]
  let pair := appendSpine double double
  lineSpine [(0,17)] (lineSpine double (lineSpine pair pair n) r) m

private theorem sequence_order (m r n : Nat) : SpineOf (sequenceStation m r n) (sequenceSpine m r n) := by
  have pair := spine_append doubleStation doubleStation (spine_leaf _) (spine_leaf _)
  exact spine_line _ _ (spine_leaf _) (spine_line _ _ (spine_leaf _) (spine_line _ _ pair pair n) r) m

private def singleExits (g : Station V) (xs : List (V×V)) :=
  ∀ p∈xs,g.enabled p.2 true=false

private theorem line_exits [DecidableEq V] [DecidableEq W] {a : Station V} {b : Station W} {xs ys}
    (ha : singleExits a xs) (hb : singleExits b ys) (k) : singleExits (line a b k) (lineSpine xs ys k) := by
  intro p mem
  rcases List.mem_append.mp mem with cells|tail
  · obtain ⟨j,_,item⟩ := List.mem_flatMap.mp cells
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp item
    exact (line_cell_slots a b k j q.2 true).1.trans (ha q hq)
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp tail
    exact (line_tail_slots a b k q.2 true).1.trans (hb q hq)

private theorem sequence_single_exits (m r n : Nat) :
    singleExits (sequenceStation m r n) (sequenceSpine m r n) := by
  have dbl : singleExits doubleStation [(0,1)] := by intro p hp;obtain rfl:=List.mem_singleton.mp hp;rfl
  have pair : singleExits Base.varPair (appendSpine [(0,1)] [(0,1)]) := by
    intro p hp
    rcases (show p=(Sum.inl 0,Sum.inl 1) ∨ p=(Sum.inr 0,Sum.inr 1) from by simpa [appendSpine,endpoints] using hp) with rfl|rfl <;> rfl
  have cl : singleExits ThreeOr.clauseStation [(0,17)] := by intro p hp;obtain rfl:=List.mem_singleton.mp hp;rfl
  exact line_exits cl (line_exits dbl (line_exits pair pair n) r) m

private theorem indexed_list (xs : List A) : (List.finRange xs.length).map xs.get=xs := by
  apply List.ext_getElem <;> simp

private theorem flat_one (xs : List A) (f : A→B) : xs.flatMap (fun a=>[f a])=xs.map f := by
  induction xs <;> simp [*]

private theorem sequence_matches (F : Formula n) :
    (railStations F).map (fun r=>endpoints RailVertex.emit (railEnds r)) =
      sequenceSpine F.length (relayNames F).length n := by
  let relay := fun (p : Fin (columns F) × Occurrence F)=>Rail.relay p.1 p.2
  have reindex : (relayNames F).map relay =
      (List.finRange (relayNames F).length).map (fun i=>relay ((relayNames F).get i)) := by
    simpa only [List.map_map] using (congrArg (List.map relay) (indexed_list (relayNames F))).symm
  simp only [railStations,←show relay=(fun (p : Fin (columns F) × Occurrence F)=>Rail.relay p.1 p.2) from rfl,
    reindex,relay,sequenceSpine,lineSpine,List.map_append,List.map_map,List.map_flatMap,
    Function.comp_def,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.cons_append,
    List.nil_append,buckets,appendSpine,railEnds,RailVertex.emit,endpoints,choosePair,relay_id_get]
  simp [List.append_assoc,List.flatMap_map,Function.comp_def,List.map_flatMap,Station.endpoints,flat_one]

private theorem follows_ring {D : V→V} (pts : Fin (k+1)→V×V) (root : V)
    (path : Follows D root ((List.finRange (k+1)).map pts) root) (i : Fin (k+1)) :
    D (pts i).2=(pts (spineNext i)).1 := by
  let xs := (List.finRange (k+1)).map pts
  have len : xs.length=k+1 := by simp [xs]
  have follow := follows_next xs root root path (i.cast len.symm)
  have head : root=(pts 0).1 := by
    have eqv := List.finRange_succ (n:=k)
    rw [eqv,List.map_cons] at path
    exact path.1
  by_cases inside : i.val<k
  · have next : i.val+1<xs.length := by rw [len];omega
    simp only [Fin.coe_cast,List.get_eq_getElem,List.getElem?_eq_getElem next,Option.map_some,Option.getD_some] at follow
    simpa [xs,spineNext,inside] using follow
  · have last : xs.length≤i.val+1 := by rw [len];omega
    simp only [Fin.coe_cast,List.getElem?_eq_none_iff.mpr last,Option.map_none,Option.getD_none] at follow
    simpa [xs,spineNext,inside] using follow.trans head

/-- In the original graph the exit of every station points to the next
entrance in precisely the geometric spine order, including the closing edge. -/
theorem base_spine_link (F : Formula n) (i : RailIndex F) :
    (Base.base F.length (relayNames F).length n).dest ((railEnds (railAt F i)).2.emit) false =
      (railEnds (railAt F (spineNext i))).1.emit := by
  let g := sequenceStation F.length (relayNames F).length n
  let X := sequenceSpine F.length (relayNames F).length n
  have follows := sequence_order F.length (relayNames F).length n _ id (fun v=>g.close.dest v false) g.entry (fun _=>rfl)
  change Follows (fun v=>g.close.dest v false) g.entry (X.map (endpoints id)) g.entry at follows
  have mapped : X.map (endpoints id)=X := List.map_id ..
  rw [mapped] at follows
  have eqv := sequence_matches F
  rw [←rail_enumerated,List.map_map] at eqv
  change _=X at eqv
  rw [←eqv] at follows
  exact follows_ring (fun i=>endpoints RailVertex.emit (railEnds (railAt F i))) g.entry follows i

theorem base_spine_exit (F : Formula n) (r : Rail F) :
    (Base.base F.length (relayNames F).length n).enabled (railEnds r).2.emit true=false := by
  have mem : endpoints RailVertex.emit (railEnds r) ∈
      (railStations F).map (fun q=>endpoints RailVertex.emit (railEnds q)) :=
    List.mem_map.mpr ⟨r,rail_station_present F r,rfl⟩
  rw [sequence_matches] at mem
  exact sequence_single_exits _ _ _ _ mem

def branchCell (F : Formula n) : Name F→RailVertex F
  | .literal c j => .clause c (ThreeOr.site j)
  | .relay k => let (j,o) := (relayNames F).get k; .relay j o 0
  | .variable x b => .variable x b 0
  | .spare b => .spare b 0

theorem branch_cell_emit (F : Formula n) (v : Name F) : (branchCell F v).emit=Base.vertex v := by
  cases v with
  | literal c j => rfl
  | relay k =>
    change atTail _ (atCell _ (relayId F ((relayNames F).get k).1 ((relayNames F).get k).2) 0)=_
    rw [relay_id_get]
    rfl
  | «variable» x b | spare b => cases b <;> rfl

private theorem exit_away (F : Formula n) (r : Rail F) (v : Name F) : (railEnds r).2.emit≠Base.vertex v := by
  rw [←branch_cell_emit F v]
  intro eqv
  have eqr := congrArg (readRail F) eqv
  simp only [read_emit_rail] at eqr
  cases r <;> cases v <;> simp [railEnds,branchCell] at eqr
  have diff : ∀ j : Fin 3, (17 : Fin 24)≠ThreeOr.site j := by decide
  exact diff _ eqr.2

theorem rail_end_darts (F : Formula n) (r : Rail F) :
    .inl (railIndex F r,false) ∈ railRow (railEnds r).1 ∧ .inl (railIndex F r,true) ∈ railRow (railEnds r).2 := by
  cases r with
  | clause c =>
    let i := railIndex F (.clause c)
    let w := clausePlacement F i (railAt_index F (.clause c))
    have left : Sum.inl (0 : Fin 5)∈clauseCell 0 := by
      apply List.mem_cons_self
    have right : Sum.inl (4 : Fin 5)∈clauseCell 17 := by
      apply List.mem_cons_of_mem
      apply List.mem_cons_self
    exact ⟨List.mem_map.mpr ⟨_,left,rfl⟩,List.mem_map.mpr ⟨_,right,rfl⟩⟩
  | relay j o | «variable» _ _ | spare _ =>
    exact ⟨List.mem_cons_self,List.mem_cons_self⟩

/-- The exit-to-entrance spine edge is realized by the same pair of mates
in the fully substituted sphere, including the last-to-first wraparound. -/
theorem surface_spine_link (F : Formula n) (s : SpokeData F) (i : RailIndex F) :
    .inl (i,true) ∈ railRow (railEnds (railAt F i)).2 ∧
    .inl (spineNext i,false) ∈ railRow (railEnds (railAt F (spineNext i))).1 ∧
    (surface s).mate (.inl (.inl (i,true)))=.inl (.inl (spineNext i,false)) := by
  have source := (rail_end_darts F (railAt F i)).2
  have dest := (rail_end_darts F (railAt F (spineNext i))).1
  simp only [railIndex_at] at source dest
  exact ⟨source,dest,surface_real_mate s (.inl (i,true))⟩

private theorem closed_spine_slot [DecidableEq W] (g : SlotGraph W) (loc : V→W)
    (ops : List (SlotGraph.Patch V)) (num : Numbering (SlotGraph.patchProgram g loc ops).Vertex)
    (u v : W) (live : g.enabled u false=true) (next : g.dest u false=v)
    (away : ∀ p,u≠loc p) :
    let P := SlotGraph.patchProgram g loc ops
    let out := num.renumber P.graph
    out.enabled (num.encode (P.original u)) false=true ∧ out.dest (num.encode (P.original u)) false=num.encode (P.original v) := by
  let P := SlotGraph.patchProgram g loc ops
  have en := PortGraphs.program_enabled g loc ops (u,false)
  have dst := PortGraphs.program_unchanged g loc ops (u,false) (fun op _ j e=>away _ (congrArg Prod.fst e))
  simp only [Numbering.renumber,num.left]
  exact ⟨en.trans live,congrArg num.encode (dst.trans (congrArg P.original next))⟩

set_option maxHeartbeats 2000000 in
theorem numbered_spine_link (F : Formula n) (i : RailIndex F) :
    let u := originalNumber F (railEnds (railAt F i)).2
    let v := originalNumber F (railEnds (railAt F (spineNext i))).1
    (numberedGraph F).enabled u false=true ∧ (numberedGraph F).dest u false=v := by
  obtain ⟨_,cubic⟩ := Degree.base_proper F.length (relayNames F).length n
  exact closed_spine_slot (Base.base F.length (relayNames F).length n) Base.vertex (routedProgram F) (numbering F)
    (railEnds (railAt F i)).2.emit (railEnds (railAt F (spineNext i))).1.emit
    (cubic.basic _) (base_spine_link F i) (exit_away F (railAt F i))

set_option maxHeartbeats 2000000 in
theorem routed_spine_exit (F : Formula n) (r : Rail F) :
    (routedGraph F).graph.enabled ((routedGraph F).original (railEnds r).2.emit) true=false :=
  (PortGraphs.program_enabled (Base.base F.length (relayNames F).length n) Base.vertex (routedProgram F)
    ((railEnds r).2.emit,true)).trans (base_spine_exit F r)

end DiceReduction.Plesnik.Layout
