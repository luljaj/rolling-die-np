import DiceReduction.FormulaRibbon
import DiceReduction.FormulaLayoutBit

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation PortGraphs SlotGraph FormulaLayoutBit Encoding GraphBit

/-- One raw cyclic entry supplied to the symbolic adjacency-table writer. -/
structure EndCode where
  key : Nat
  mateKey : Nat
  outgoing : Bool
deriving DecidableEq, Repr

def polygonEndCode (i exit e : Nat) (b : Bool) : EndCode :=
  ⟨stationDartKey i (2*e+b.toNat),stationDartKey i (2*e+(!b).toNat),if e<exit then !b else b⟩

def clauseEndCode (i e : Nat) (b : Bool) : EndCode :=
  ⟨stationDartKey i (2*e+b.toNat),stationDartKey i (2*e+(!b).toNat),!b⟩

def hubEndCode (k e : Nat) (b : Bool) : EndCode :=
  ⟨hubDartKey k (2*e+b.toNat),hubDartKey k (2*e+(!b).toNat),!b⟩

def spineEndCode (size i : Nat) (departure : Bool) : EndCode :=
  ⟨spineDartKey i departure,spineDartKey (if departure then (if i<size-1 then i+1 else 0)
    else if i=0 then size-1 else i-1) (!departure),departure⟩


/-- Number of ports on this page with the given base vertex as their origin. -/
def sideCount (hs : List HubRecord) (top : Bool) (v : Nat) : Nat :=
  ((hs.filter (fun h => h.top == top)).flatMap (fun h => (opSlots h.op).filter (fun t => t.1 == v))).length

def layoutStationCount (m r n : Nat) := m+r+2*n+2

def layoutClauseRow (size i a : Nat) : List EndCode :=
  ((splitClause.rings[a]?).getD []).map fun d =>
    if d.val<5 then spineEndCode size i (d.val != 0)
    else clauseEndCode i ((d.val-5)/2) ((d.val-5)%2==1)

def layoutPolygonRow (size i upper lower : Nat) (departure : Bool) : List EndCode :=
  let exit := upper+1
  let point := if departure then exit else 0
  let prev := if departure then upper else upper+lower+1
  [spineEndCode size i departure,polygonEndCode i exit point false,polygonEndCode i exit prev true]

def layoutBoundaryEnd (m : Nat) (hs : List HubRecord) (k : Nat) (h : HubRecord) (p : Nat) : EndCode :=
  let t := ((opSlots h.op)[p/2]?).getD (0,false)
  let v := t.1
  let dest := p%2==1
  if v < 24*m then
    let i := v/24
    let lit := v%24/8
    if dest then clauseEndCode i (35+lit) false else clauseEndCode i (12*lit) true
  else
    let i := m+(v-24*m)/2
    let upper := sideCount hs true v
    let lower := sideCount hs false v
    let a := sideCount (hs.drop (k+1)) h.top v
    let point := if h.top then a+1 else upper+lower+1-a
    let first := h.top == dest
    if first then polygonEndCode i (upper+1) point false
    else polygonEndCode i (upper+1) (point-1) true

def layoutHubRows (m : Nat) (hs : List HubRecord) (k : Nat) (h : HubRecord) : List (List EndCode) :=
  let convert (portCount : Nat) (rings : List (List Nat)) := rings.map fun row =>
    (if h.top then row.reverse else row).map fun d =>
      if d<portCount then layoutBoundaryEnd m hs k h d
      else hubEndCode k ((d-portCount)/2) ((d-portCount)%2==1)
  match h.op with
  | .single _ => convert 4 (singleDisk.rings.map (List.map Fin.val))
  | .crossing _ _ => convert 8 (crossDisk.rings.map (List.map Fin.val))

def numericRows (m r n : Nat) (hs : List HubRecord) : List (List EndCode) :=
  let size := layoutStationCount m r n
  let clauses := (List.range m).flatMap fun i => (List.range 24).map (layoutClauseRow size i)
  let polygons := (List.range (r+2*n+2)).flatMap fun j =>
    let v := 24*m+2*j
    [false,true].map (layoutPolygonRow size (m+j) (sideCount hs true v) (sideCount hs false v))
  clauses ++ polygons ++ hs.zipIdx.flatMap (fun (h,k) => layoutHubRows m hs k h)

def ribbonOfRows (rows : List (List EndCode)) : Encoding.Bits :=
  Symbolic.pack (rows.zipIdx.flatMap (fun (row,i) => row.map (fun e => (e.key,i))))
    ((Encoding.unary rows.length).map Symbolic.Piece.bit ++
      rows.flatMap (GraphBit.Ribbon.fans EndCode.outgoing EndCode.mateKey))

end DiceReduction.Plesnik.Layout
