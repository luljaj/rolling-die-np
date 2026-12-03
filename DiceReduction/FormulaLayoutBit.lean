import DiceReduction.PlesnikHubs
import DiceReduction.PlesnikNumbering
import DiceReduction.CookBitCompiler

namespace DiceReduction.FormulaLayoutBit
open Plesnik Plesnik.Layout SlotGraph Encoding

/-- The host tags are written in the template's own order. A crossing keeps
    both ordered couplings, including the upper coupling's scheduled swap. -/
structure HubRecord where
  top : Bool
  op : Patch Nat

def denseSource (F : Formula n) (b : Name F) : Nat :=
  ((Numbering.baseNumbering F.length (relayNames F).length n).encode (Base.vertex b)).val

def hubRecord (F : Formula n) (h : ScheduledHub F) : HubRecord :=
  ⟨h.top, h.op.map (denseSource F)⟩

def encodeTag (t : Tag Nat) : Bits := unary t.1 ++ [t.2]
def encodeCoupling (c : Coupling Nat) : Bits := encodeTag c.1 ++ encodeTag c.2
def encodeHub (h : HubRecord) : Bits :=
  match h.op with
  | .single c => [h.top,false] ++ encodeCoupling c
  | .crossing c d => [h.top,true] ++ encodeCoupling c ++ encodeCoupling d

/-- Three self-delimiting unary counts give clause stations, relay doubles and
    variables. Each hub starts with a true marker. A false marker ends the list. -/
def encodeLayout (m r n : Nat) (hs : List HubRecord) : Bits :=
  unary m ++ unary r ++ unary n ++ (hs.flatMap (fun h => true :: encodeHub h)) ++ [false]

/-- The canonical layout stream of the scheduled oriented Plesník construction. -/
def layoutOf (F : Formula n) : Bits :=
  encodeLayout F.length (relayNames F).length n ((hubProgram F).map (hubRecord F))

theorem layout_ops (F : Formula n) :
    (((hubProgram F).map (hubRecord F)).map HubRecord.op) = (routedProgram F).map (Patch.map (denseSource F)) := by
  rw [← hub_program_ops]
  simp [List.map_map,hubRecord,Function.comp_def]

end DiceReduction.FormulaLayoutBit
