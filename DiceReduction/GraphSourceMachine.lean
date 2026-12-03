import DiceReduction.GraphSourceSize

namespace DiceReduction.Graph
open Plane Plane.Machine Verifier Encoding

/-- Bounded-degree input uses two actual indexed tables of clockwise
incoming and outgoing neighbors. Each record contains one vertex index
and one optional additional vertex index. -/
structure AdjacencyTables (n : Nat) where
  outgoing : Vector (Ports (Fin n)) n
  incoming : Vector (Ports (Fin n)) n
  arcs : ∀ i j : Fin n, j∈(outgoing[i.val]).list ↔ i∈(incoming[j.val]).list

def AdjacencyTables.incidence {n} (T : AdjacencyTables n) : Incidence n :=
  ⟨fun i => T.outgoing[i.val],fun i => T.incoming[i.val],T.arcs⟩

/-- Iterate backwards over all indices, emitting the result in forward
order. The callback used below reads a bounded number of vector cells
and instantiates a fixed-size list of pins or contacts. -/
def enumerateP {n A} (entry : Fin n → A) (k : Nat) (bound : k≤n) (rest : List A) : Proc (List A) :=
  match k with
  | 0 => .ret rest
  | j+1 => .tick (fun _ => enumerateP entry j (by omega) (entry ⟨j,by omega⟩::rest))

theorem eval_enumerate {n A} (entry : Fin n→A) (k : Nat) (bound : k≤n) (rest : List A) :
    Eval (enumerateP entry k bound rest) k
      ((List.finRange k).map (fun i => entry ⟨i.val,by have := i.isLt; omega⟩) ++ rest) := by
  induction k generalizing rest with
  | zero => exact .ret _
  | succ k ih =>
    rw [List.finRange_succ_last,List.map_append,List.map_map]
    simp only [List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
    exact .tick (ih (by omega) _)

theorem enumerate_all {n A} (entry : Fin n→A) (rest : List A) :
    Eval (enumerateP entry n (Nat.le_refl _) rest) n ((List.finRange n).map entry++rest) := by
  exact eval_enumerate entry n _ rest

def rowsP {n} (I : Incidence n) : Proc (List (List (Contact I.options))) :=
  .call (fun _ => enumerateP (fun k => I.fan.ring (.proxy k)) n (by omega) [])
    (fun proxy => enumerateP (fun i => I.fan.ring (.main i)) (n+1) (by omega) proxy)

theorem eval_rows {n} (I : Incidence n) : Eval (rowsP I) (2*n+3) (rings I.fan.lists) := by
  let proxy := (List.finRange n).map (fun k => I.fan.ring (.proxy k))
  have p : Eval (enumerateP (fun k => I.fan.ring (.proxy k)) n (by omega) []) n proxy := by
    simpa [proxy] using enumerate_all (fun k => I.fan.ring (.proxy k)) []
  have rows := Eval.call (p:=fun _ => enumerateP (fun k => I.fan.ring (.proxy k)) n (by omega) [])
    (f:=fun z => enumerateP (fun i => I.fan.ring (.main i)) (n+1) (by omega) z) p
    (enumerate_all (fun i => I.fan.ring (.main i)) proxy)
  simpa [rowsP,rings,vertices,Fan.lists,List.map_map,Function.comp_def,proxy,Nat.two_mul,
    Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using rows

def boxesP {n} (I : Incidence n) : Proc (List (Disk (Pin I.options))) :=
  .call (fun _ => enumerateP (tailBox I.small) n (by omega) []) fun tails =>
  .call (fun _ => enumerateP (fun i => markBox (.proxy i)) n (by omega) tails) fun ps =>
    enumerateP (fun i => markBox (.main i)) (n+1) (by omega) ps

theorem eval_boxes {n} (I : Incidence n) : Eval (boxesP I) (3*n+5) (boxes I.small) := by
  let ts := (List.finRange n).map (tailBox I.small)
  let mp := fun i : Fin n => markBox (O:=I.options) (.proxy i)
  let mm := fun i : Main n => markBox (O:=I.options) (.main i)
  have t : Eval (enumerateP (tailBox I.small) n (by omega) []) n ts := by
    simpa [ts] using enumerate_all (tailBox I.small) []
  have endProof := Eval.call (p:=fun _ => enumerateP mp n (by omega) ts)
    (f:=fun z => enumerateP mm (n+1) (by omega) z) (enumerate_all mp ts)
    (enumerate_all mm (_++ts))
  have complete := Eval.call (p:=fun _ => enumerateP (tailBox I.small) n (by omega) [])
    (f:=fun z => Proc.call (fun _ => enumerateP mp n (by omega) z)
      (fun ps => enumerateP mm (n+1) (by omega) ps)) t endProof
  rw [show 3*n+5 = n+(n+(n+1)+2)+2 by omega]
  simpa [boxesP,boxes,vertices,ts,mp,mm,List.map_map,Function.comp_def,List.append_assoc] using complete

def sourceRowsP {n} (T : AdjacencyTables (n+1)) :
    Proc (List (List (Contact T.incidence.cut.options)) × List (Disk (Pin T.incidence.cut.options))) :=
  let I := T.incidence.cut
  .call (fun _ => rowsP I) fun rs =>
  .call (fun _ => boxesP I) fun ds => .ret (rs,ds)

theorem eval_source_rows {n} (T : AdjacencyTables (n+1)) :
    Eval (sourceRowsP T) (5*(2*n+1)+12) (rings T.incidence.cut.fan.lists,boxes T.incidence.cut.small) := by
  let I := T.incidence.cut
  have box := Eval.call (p:=fun _ => boxesP I) (f:=fun ds => Proc.ret (rings I.fan.lists,ds))
    (eval_boxes I) (.ret _)
  have both := Eval.call (p:=fun _ => rowsP I) (f:=fun rs =>
    Proc.call (fun _ => boxesP I) (fun ds => Proc.ret (rs,ds))) (eval_rows I) box
  simpa only [sourceRowsP,show 5*(2*n+1)+12 = (2*(2*n+1)+3)+(3*(2*n+1)+5+0+2)+2 by omega] using both

inductive SourceState {n} (O : Options n) : Type 1 where
  | building (pc : Config (List (List (Contact O)) × List (Disk (Pin O))))
  | compiled (pc : DiskBitState)

def sourceStep {n O} : Transition (@SourceState n O) (Option Bits)
  | .building pc => match step pc with
    | .inr later => .inr (.building later)
    | .inl (rows,ds) => .inr (.compiled (ringInitial rows ds))
  | .compiled pc => match bitsStep pc with
    | .inl answer => .inl answer
    | .inr later => .inr (.compiled later)

private theorem lift_ring_run {n O pc t out} (r : Executes bitsStep pc t out) :
    Executes (@sourceStep n O) (.compiled pc) t out := by
  induction r with
  | done h => exact .done (by simp [sourceStep,h])
  | more h _ ih => exact .more (by simp [sourceStep,h]) ih

private theorem lift_rows_run {n O pc t rows ds k out} (r : Executes step pc t (rows,ds))
    (later : Executes bitsStep (@ringInitial n O rows ds) k out) :
    Executes sourceStep (.building pc) (k+t) out := by
  generalize hp : (rows,ds) = value at r
  induction r with
  | done h => rw [←hp] at h; exact .more (by simp [sourceStep,h]) (lift_ring_run later)
  | more h _ ih => exact .more (by simp [sourceStep,h]) (ih hp)

def sourceTableClock (n : Nat) := sourceRingClock n + (5*(2*n+1)+13)

/-- Starting with the two bounded-degree adjacency tables, the machine
constructs all rings/disks, compiles the plane map, and emits board bits. -/
theorem source_table_machine {n} (T : AdjacencyTables (n+1)) :
    ∃ t ≤ sourceTableClock n, Executes sourceStep (.building (.run (sourceRowsP T) .nil)) t
      (diskBits (exterior T.incidence.cut.fan.lists.order) (boxes T.incidence.cut.small)) := by
  obtain ⟨k,time,run⟩ := from_cut_rows T.incidence
  refine ⟨k+(5*(2*n+1)+12+1),by unfold sourceTableClock; omega,?_⟩
  exact lift_rows_run (eval_source_rows T).exec run

end DiceReduction.Graph