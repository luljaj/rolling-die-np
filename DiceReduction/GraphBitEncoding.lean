import DiceReduction.GraphSourceMachine

namespace DiceReduction.GraphBit
open Graph Encoding

/-- A clockwise fan starts with the unary first neighbor. A false flag ends
a singleton fan. A true flag introduces a second unary neighbor. -/
def encodePorts {n : Nat} (p : Ports (Fin n)) : Bits :=
  unary p.first.val ++ match p.extra with
  | none => [false]
  | some v => true :: unary v.val

/-- The vertex count followed by one row per vertex, in index order.
Each row contains the outgoing fan followed by the incoming fan. -/
def encodeTables {n : Nat} (t : AdjacencyTables n) : Bits :=
  unary n ++ (List.finRange n).flatMap fun i =>
    encodePorts (t.incidence.outgoing i) ++ encodePorts (t.incidence.incoming i)

end DiceReduction.GraphBit