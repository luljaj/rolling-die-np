import DiceReduction.Bank
import DiceSwitch.Wiring

namespace DiceReduction.StrandCounts
open Strip

def fiveColors (w : Fin 32) : List Bool := List.ofFn fun i : Fin 5 => w.val.testBit i.val

/-- The five upper colors plus the five lower colors in clockwise order. -/
def portColors (top bottom : Fin 32) : List Bool :=
  fiveColors top ++ (fiveColors bottom).reverse

def obeysPairing (right : Bool) (top bottom : Fin 32) : Bool :=
  let cs := portColors top bottom
  let exits := if right then DiceSwitch.rightExits else DiceSwitch.leftExits
  (List.finRange 10).all fun i =>
    match exits[i.val]! with
    | some j => cs[i.val]! == cs[j.val]!
    | none => false

/-- The transition agrees entry-by-entry with the port equalities of the
    machine-checked physical switch, including the lower indexing reversal. -/
theorem switch_coefficients : ∀ (m : Bool) (top bottom : Fin 32),
    switchAction m (fun xs => if xs = fiveColors top then 1 else 0) (fiveColors bottom) =
      (if obeysPairing m top bottom then 1 else 0) := by
  set_option maxRecDepth 15000 in
  set_option maxHeartbeats 0 in decide

def runGates (m : Bool) (gs : List Gate) (f : State) : State :=
  gs.foldl (fun s g => applyGate m switchAction g s) f

private theorem only_rigid (m : Bool) (ids : List Nat) (f : State) :
    runGates m (ids.map Gate.rigid) f = runRigid ids f := by
  simp [runGates,runRigid,List.foldl_map,applyGate]

private theorem reversed_lanes {i a : Nat} (hi : i ≤ a) :
    (List.range (a-i)).map (fun j => a-1-j) =
    ((List.range (a-i)).map (fun j => i+j)).reverse := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  have bound : j < a-i := by simpa only [List.length_map,List.length_range] using h₁
  simp [List.getElem_reverse]
  omega

theorem birth_expansion {i a : Nat} (hi : i ≤ a) (m : Bool) (k : Nat)
    (f : State) (live : AtLeast a (bank a k f)) :
    runGates m (expand a (.birth i)) (bank a (k+1) f) =
    bank (a+2) k (atLane i cup f) := by
  have law := shift_left i (a-i) (f := bank a k f)
  rw [show i+(a-i)=a by omega] at law
  have ids : expand a (.birth i) =
      (((List.range (a-i)).map (fun j => a-1-j)).map Gate.rigid) := by
    simp [expand,List.map_map,Function.comp_def]
  rw [ids,only_rigid,reversed_lanes hi]
  exact (law live).trans (birth_bank hi k f)

theorem death_expansion {i a : Nat} (hi : i+2 ≤ a) (m : Bool) (k : Nat) (f : State) :
    runGates m (expand a (.death i)) (bank a k f) =
    bank (a-2) (k+1) (atLane i cap f) := by
  let g := atLane i cap (bank a k f)
  have ids : expand a (.death i) =
      .rigid i :: (((List.range (a-(i+2))).map (fun j => i+j+1)).map Gate.rigid) := by
    simp [expand,List.map_map,Function.comp_def,Nat.add_right_comm]
  rw [ids]
  change runGates m _ (atLane i rigid (bank a k f)) = _
  rw [rigid_factors,only_rigid,shift_right,show i+(a-(i+2))=a-2 by omega,death_bank hi]
  rfl

theorem switch_expansion {i a : Nat} (hi : i+5 ≤ a) (m : Bool) (k : Nat) (f : State) :
    runGates m (expand a (.switch i)) (bank a k f) =
    bank a k (atLane i (switchAction m) f) := switch_bank m hi k f

end DiceReduction.StrandCounts
