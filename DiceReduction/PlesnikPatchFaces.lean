import DiceReduction.PlesnikPatchData

namespace DiceReduction.Plesnik.PortGraphs
open Graph.Rotation DiskData

/-! Each row lists the clockwise darts at a real gadget vertex, starting
at an arbitrary corner. The face table uses boundary sectors first and
then the bounded faces. The graph checks recover directed endpoints from
these rows and compare them with the actual slot-graph construction. -/

def singleDisk : DiskData 4 10 3 where
  rings := [[7,4,0],
    [17,6,8],
    [10,9,13],
    [23,12,1],
    [14,3,5],
    [19,15,16],
    [11,20,18],
    [22,2,21]]
  fronts := #v[4,0,4,1,1,5,6,5,6,1,4,3,4,5,3,5,6,3,6,2]
  nonemptyBoundary := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem single_disk_fills : Fills singleDisk.patch (List.finRange 4) :=
  fills (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem single_disk_digraph : singleDisk.directed.Perm (edges singleArcs) := by decide

def crossDisk : DiskData 8 80 25 where
  rings := [[11,8,0],
    [10,12,39],
    [17,14,13],
    [16,1,51],
    [18,5,33],
    [20,23,19],
    [24,22,45],
    [4,25,26],
    [28,30,9],
    [85,32,65],
    [36,34,21],
    [38,109,89],
    [40,42,15],
    [133,44,113],
    [27,48,46],
    [50,157,137],
    [55,52,6],
    [54,56,67],
    [61,58,57],
    [60,7,73],
    [62,64,53],
    [66,69,63],
    [70,68,59],
    [72,31,71],
    [74,77,29],
    [76,91,78],
    [83,79,80],
    [97,84,82],
    [88,86,75],
    [87,93,90],
    [81,92,94],
    [96,95,37],
    [101,98,35],
    [100,102,115],
    [107,104,103],
    [106,108,121],
    [110,112,99],
    [114,117,111],
    [118,116,105],
    [120,43,119],
    [122,125,41],
    [124,139,126],
    [131,127,128],
    [130,145,132],
    [136,134,123],
    [135,141,138],
    [129,140,142],
    [143,49,144],
    [146,47,149],
    [161,148,150],
    [151,155,152],
    [156,167,154],
    [147,158,3],
    [160,163,159],
    [162,153,164],
    [165,166,2]]
  fronts := #v[8,0,8,1,1,9,10,9,10,1,11,5,11,12,5,12,13,5,13,4,8,14,14,0,11,6,15,12,11,15,8,9,10,16,16,9,13,12,17,4,13,17,10,2,18,6,18,7,7,19,20,19,20,7,18,14,14,6,18,19,14,19,20,14,20,0,8,21,14,21,22,14,22,23,14,23,11,14,15,21,8,15,22,21,22,15,15,23,11,23,24,12,24,15,15,25,26,25,26,15,15,9,24,16,16,12,24,25,16,25,26,16,26,9,10,27,16,27,28,16,28,29,16,29,13,16,17,27,10,17,28,27,28,17,17,29,13,29,30,4,30,17,17,31,32,31,32,17,17,2,30,3,30,31,3,31,32,3,32,2]
  nonemptyBoundary := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cross_disk_fills : Fills crossDisk.patch (List.finRange 8) :=
  fills (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cross_disk_digraph : crossDisk.directed.Perm (edges crossArcs) := by decide

def clauseDisk : DiskData 8 32 9 where
  rings := [[0,1,8],
    [2,10,15],
    [17,12,9],
    [23,16,14],
    [13,20,18],
    [27,21,22],
    [19,29,24],
    [47,28,26],
    [11,3,30],
    [4,32,37],
    [39,34,31],
    [45,38,36],
    [35,42,40],
    [49,43,44],
    [41,51,46],
    [67,50,48],
    [33,5,52],
    [6,7,57],
    [59,54,53],
    [56,65,58],
    [55,62,60],
    [69,63,64],
    [61,71,66],
    [25,70,68]]
  fronts := #v[2,0,3,8,9,0,2,8,9,2,10,0,9,10,9,8,11,0,10,8,11,10,4,8,5,12,13,8,4,12,13,4,14,8,13,14,13,12,11,8,14,12,11,14,6,12,15,12,6,0,15,6,16,12,15,16,15,0,11,12,16,0,11,16]
  nonemptyBoundary := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem clause_disk_fills : Fills clauseDisk.patch (List.finRange 8) :=
  fills (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem clause_disk_digraph : clauseDisk.directed.Perm (edges clauseArcs) := by decide

end DiceReduction.Plesnik.PortGraphs

