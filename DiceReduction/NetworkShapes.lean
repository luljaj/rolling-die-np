import DiceReduction.BottomCap

namespace DiceReduction.Network
open Printer Strip DiceSwitch

def topWire (j : Nat) : Wire :=
  if j<2 then ⟨.endpoint (j==1),.seam 12 j⟩
  else ⟨.seam 12 (2*(j-1)),.seam 12 (2*(j-1)+1)⟩

def topWires (w : Nat) : List Wire := (List.range (w/2+1)).map topWire

def switchPort (start a : Nat) (i : Cell) : Port :=
  .seam (if i.val < 5 then start else start+20) (a+col i)

def through (start height x : Nat) : Wire := ⟨.seam start x,.seam (start+height) x⟩

def switchWires (w start a : Nat) (right : Bool) : List Wire :=
  ((entryPorts right).map fun i => ⟨switchPort start a i,switchPort start a (gateExit right i)⟩) ++
    (inactiveCols w a).map (through start 20)

def rigidWires (w start a : Nat) : List Wire :=
  [⟨.seam start a,.seam start (a+1)⟩,
   ⟨.seam (start+16) a,.seam (start+16) (a+1)⟩] ++
    ((List.range w).filter (fun x => x != a && x != a+1)).map (through start 16)

def gateWires (w start : Nat) (g : Gate) (right : Bool) : List Wire :=
  match g with
  | .rigid a => rigidWires w start a
  | .switch a => switchWires w start a right

def bottomWires (w y : Nat) : List Wire :=
  (List.range (w/2)).map fun i => ⟨.seam y (2*i),.seam y (2*i+1)⟩

/-- Choice function indexed by the absolute top row of each band; only its
    values at switch rows matter. The first band starts at absolute row 12. -/
def bodyWires (w : Nat) (choice : Nat → Bool) : Nat → List Gate → List Wire
  | _, [] => []
  | start, g::gs => gateWires w start g (choice start) ++ bodyWires w choice (start+span g) gs

def circuitWires (w : Nat) (gs : List Gate) (choice : Nat → Bool) : List Wire :=
  topWires w ++ bodyWires w choice 12 gs ++ bottomWires w (endRow gs)

theorem gateExit_involution : ∀ (b : Bool) (i : Cell), gateExit b (gateExit b i)=i := by decide
theorem gateExit_ne : ∀ (b : Bool) (i : Cell), gateExit b i≠i := by decide
theorem switch_ports_exact : ∀ b : Bool,
    ((entryPorts b).flatMap (fun i => [i,gateExit b i])).Perm (List.finRange 10) := by decide
theorem gateExit_table : ∀ b : Bool, (List.ofFn fun i => some (gateExit b i)) =
    (if b then rightExits else leftExits) := by decide

end DiceReduction.Network
