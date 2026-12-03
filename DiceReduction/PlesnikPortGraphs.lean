import DiceReduction.PlesnikCrossedPair
import DiceReduction.PlesnikStagePatterns

namespace DiceReduction.Plesnik.PortGraphs
open SlotGraph

/-- Terminal pairs are numbered in boundary order: the even terminal is
the source stub and the following odd terminal the destination stub. -/
def stubs (k : Nat) : SlotGraph (Fin (2*k+2)) where
  root := 0
  enabled i b := i.val % 2 == 0 && !b
  dest i _ := ⟨(i.val+1)%(2*k+2),Nat.mod_lt _ (by omega)⟩

def single := (stubs 1).xor (0,false) (2,false)
/-- The two pairs alternate around the boundary. With both source stubs
preceding their destination stubs clockwise, the second pair runs from
the last site to the second. -/
def crossing := crossed (stubs 3) ((0,false),(4,false)) ((6,false),(2,false))

def extend (xs : List V) (ys : List W) : List (Sum V W) := xs.map Sum.inl ++ ys.map Sum.inr

def expandedList (xs : List V) : (k : Nat) → List (expanded k V)
  | 0 => xs
  | k+1 => expandedList (extend xs (List.finRange 8)) k

theorem extend_all {xs : List V} {ys : List W} (hx : ∀ v,v∈xs) (hy : ∀ v,v∈ys) :
    ∀ u,u∈extend xs ys := by
  rintro (v|w) <;> simp [extend,hx,hy]

theorem expanded_all {xs : List V} (h : ∀ v,v∈xs) (k) : ∀ u,u∈expandedList xs k := by
  induction k generalizing V with
  | zero => exact h
  | succ k ih => exact ih (extend_all h (fun i => List.mem_ofFn.mpr ⟨i,rfl⟩))

def singleList := extend (List.finRange 4) (List.finRange 8)
def coreList := extend (extend (List.finRange 8) (List.finRange 8))
  ((List.finRange 4).flatMap fun i => [(i,false),(i,true)])
def crossList := expandedList coreList 5

theorem single_all : ∀ u,u∈singleList := by
  apply extend_all <;> exact fun i => List.mem_ofFn.mpr ⟨i,rfl⟩
theorem cross_all : ∀ u,u∈crossList := by
  apply expanded_all
  apply extend_all
  · apply extend_all <;> exact fun i => List.mem_ofFn.mpr ⟨i,rfl⟩
  · rintro ⟨i,b⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,by cases b <;> simp⟩

/-- The directed adjacency table on the enumerated vertices, including the
boundary stubs. Computing it from the same graph used for Hamiltonicity
ties the embedding check to the actual edges of the gadgets. -/
def arcs [DecidableEq V] (g : SlotGraph V) (vs : List V) : List (List Nat) :=
  vs.map fun v => ([false,true].filter (g.enabled v)).map (fun b => vs.idxOf (g.dest v b))

def singleArcs := arcs single singleList
def crossArcs := arcs crossing crossList

/-- The six bypass endpoints are exposed in level order on the right of
the clause. The entry and exit of the entire station are the other two ports. -/
def clauseArcs : List (List Nat) :=
  [[8],[],[9],[],[17],[],[25],[]] ++
  (List.finRange 24).map fun v =>
    if v=17 then [7] else
    (ThreeOr.next v).map fun w =>
      if (v.val%8==0 && w.val==v.val+1) then 2*(v.val/8)+1 else 8+w.val

/-- Before contracting the three spokes, the original bypass is split at
a trivalent site. Terminals 1, 2 and 3 carry spokes, 0 enters and 4 exits. -/
def splitClauseArcs : List (List Nat) :=
  [[5],[],[],[],[]] ++
  (List.finRange 24).map (fun v =>
    if v=17 then [4] else (ThreeOr.next v).map (fun w =>
      if (v.val%8==0 && w.val==v.val+1) then 29+v.val/8 else 5+w.val)) ++
  [[6,1],[14,2],[22,3]]

end DiceReduction.Plesnik.PortGraphs

