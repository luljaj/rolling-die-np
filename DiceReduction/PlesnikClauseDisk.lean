import DiceReduction.PlesnikPatchData

namespace DiceReduction.Plesnik.PortGraphs
open Graph.Rotation DiskData

/-- The clause station with a spoke on each of its three bypass arcs. Rows
0 through 23 correspond to the source figure. The remaining three rows
are the split points whose spokes get contracted into the XOR centers. -/
def splitClause : DiskData 5 38 12 where
  rings := [[0,5,7],
    [76,9,14],
    [11,8,16],
    [15,13,22],
    [17,12,19],
    [21,26,20],
    [23,18,28],
    [25,48,27],
    [10,29,31],
    [78,33,38],
    [35,32,40],
    [39,37,46],
    [41,36,43],
    [45,50,44],
    [47,42,52],
    [49,70,51],
    [34,53,55],
    [80,4,60],
    [62,57,56],
    [59,68,61],
    [58,65,63],
    [72,66,67],
    [64,74,69],
    [73,71,24],
    [1,75,6],
    [2,77,30],
    [3,79,54]]
  fronts := #v[1,5,5,0,2,6,7,0,5,6,7,5,8,0,7,8,7,6,9,0,8,6,9,8,2,10,10,6,3,11,12,6,10,11,12,10,13,6,12,13,12,11,9,6,13,11,9,13,3,14,14,11,15,11,14,0,15,14,16,11,15,16,15,0,9,11,16,0,9,16,2,5,3,10,4,14]
  nonemptyBoundary := by decide

set_option maxHeartbeats 0 in
theorem splitClause_fills : Fills splitClause.patch (List.finRange 5) := fills (by decide)

set_option maxHeartbeats 0 in
theorem splitClause_digraph :
    (splitClause.directedWith (·==0)).Perm (edges splitClauseArcs) := by decide

end DiceReduction.Plesnik.PortGraphs

