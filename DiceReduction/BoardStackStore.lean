import DiceReduction.StackRoutineMachine
import DiceReduction.MarkedVerifier

namespace DiceReduction.BoardStack
open Cook.Tape Cook.Tape.Stacks
open Encoding

abbrev Digit := Fin 7
structure Cell where
  first : Bool
  last : Bool
  digit : Digit
  deriving DecidableEq

inductive Symbol where
  | bit (b : Bool)
  | tick
  | cell (c : Cell)
  deriving DecidableEq

instance : Listed Cell := ⟨⟨Listing.prod Listing.bool (Listing.prod Listing.bool (Listing.fin 7)) |>.values.map
  (fun (fl,(lr,d)) => Cell.mk fl lr d),fun ⟨fl,lr,d⟩ => List.mem_map.mpr
    ⟨(fl,lr,d),(Listing.prod Listing.bool (Listing.prod Listing.bool (Listing.fin 7))).complete _,rfl⟩⟩⟩

instance : Listed Symbol := ⟨⟨[.bit false,.bit true,.tick] ++ (Listed.listing (α:=Cell)).values.map Symbol.cell,
  fun s => by cases s with
    | bit b => cases b <;> simp
    | tick => simp
    | cell c => simp [Listed.listing.complete]⟩⟩

abbrev Reg := Fin 8
abbrev Routine (A : Type) := Cook.Tape.Stacks.Routine Symbol Reg A
abbrev Mem := Memory Symbol Reg

structure Store where
  input : List Bool := []
  raw : List Bool := []
  height : Nat := 0
  width : Nat := 0
  count : Nat := 0
  left : List Cell := []
  right : List Cell := []
  remaining : Nat := 0
  deriving Inhabited

namespace Store

def contents (s : Store) (i : Reg) : List Symbol := match i.val with
  | 0 => s.input.map Symbol.bit | 1 => s.raw.map Symbol.bit
  | 2 => List.replicate s.height .tick | 3 => List.replicate s.width .tick
  | 4 => List.replicate s.count .tick | 5 => s.left.map Symbol.cell
  | 6 => s.right.map Symbol.cell | _ => List.replicate s.remaining .tick

private theorem byRegister (f : Reg → Prop) (a : f 0) (b : f 1) (c : f 2) (d : f 3)
    (e : f 4) (x : f 5) (y : f 6) (z : f 7) : ∀ i, f i := by
  rintro ⟨i,h⟩
  match i with
  | 0 => exact a | 1 => exact b | 2 => exact c | 3 => exact d
  | 4 => exact e | 5 => exact x | 6 => exact y | 7 => exact z | _+8 => omega

def initial (x : Bits) : Store := {input:=x.reverse}

theorem initial_tape (p : Routine Unit) (x : Bits) :
    initialMemory (Cook.Tape.Stacks.Routine.compiled p 0 Symbol.bit) x = (initial x).contents := by
  funext i
  apply byRegister _ _ _ _ _ _ _ _ _ i <;>
    simp +decide [initialMemory,Cook.Tape.Stacks.Routine.compiled,Stacks.set,initial,contents,List.map_reverse]

end Store

/-- A typed view of one physical stack; encoding is injective on its element type. -/
structure Field (A : Type) where
  reg : Reg
  encode : A → Symbol
  decode : Symbol → Option A
  inverse : ∀ a, decode (encode a)=some a
  vals : Store → List A
  write : Store → List A → Store
  contents : ∀ s, s.contents reg = (vals s).map encode
  written : ∀ s xs, (write s xs).contents = Stacks.set s.contents reg (xs.map encode)

def bitCode : Symbol → Option Bool | .bit b => some b | _ => none
def tickCode : Symbol → Option Unit | .tick => some () | _ => none
def cellCode : Symbol → Option Cell | .cell c => some c | _ => none

private theorem map_ticks (xs : List Unit) : xs.map (fun _ => Symbol.tick) = List.replicate xs.length .tick := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.replicate_succ,ih]

def rawInput : Field Bool where
  reg := 0
  encode := Symbol.bit
  decode := bitCode
  inverse _ := rfl
  vals s := s.input
  write s xs := {s with input:=xs}
  contents s := by simp [Store.contents]
  written s xs := by
    funext i
    apply Store.byRegister _ _ _ _ _ _ _ _ _ i <;> simp +decide [Store.contents,Stacks.set]

def stream : Field Bool where
  reg := 1
  encode := Symbol.bit
  decode := bitCode
  inverse _ := rfl
  vals s := s.raw
  write s xs := {s with raw:=xs}
  contents s := by simp [Store.contents]
  written s xs := by
    funext i
    apply Store.byRegister _ _ _ _ _ _ _ _ _ i <;> simp +decide [Store.contents,Stacks.set]

def rows : Field Unit where
  reg := 2
  encode := fun _ => Symbol.tick
  decode := tickCode
  inverse _ := rfl
  vals s := List.replicate s.height ()
  write s xs := {s with height:=xs.length}
  contents s := by simp [Store.contents,map_ticks]
  written s xs := by
    funext i
    apply Store.byRegister _ _ _ _ _ _ _ _ _ i <;> simp +decide [Store.contents,Stacks.set,map_ticks]

def columns : Field Unit where
  reg := 3
  encode := fun _ => Symbol.tick
  decode := tickCode
  inverse _ := rfl
  vals s := List.replicate s.width ()
  write s xs := {s with width:=xs.length}
  contents s := by simp [Store.contents,map_ticks]
  written s xs := by
    funext i
    apply Store.byRegister _ _ _ _ _ _ _ _ _ i <;> simp +decide [Store.contents,Stacks.set,map_ticks]

def scratch : Field Unit where
  reg := 4
  encode := fun _ => Symbol.tick
  decode := tickCode
  inverse _ := rfl
  vals s := List.replicate s.count ()
  write s xs := {s with count:=xs.length}
  contents s := by simp [Store.contents,map_ticks]
  written s xs := by
    funext i
    apply Store.byRegister _ _ _ _ _ _ _ _ _ i <;> simp +decide [Store.contents,Stacks.set,map_ticks]

def before : Field Cell where
  reg := 5
  encode := Symbol.cell
  decode := cellCode
  inverse _ := rfl
  vals s := s.left
  write s xs := {s with left:=xs}
  contents s := by simp [Store.contents]
  written s xs := by
    funext i
    apply Store.byRegister _ _ _ _ _ _ _ _ _ i <;> simp +decide [Store.contents,Stacks.set]

def after : Field Cell where
  reg := 6
  encode := Symbol.cell
  decode := cellCode
  inverse _ := rfl
  vals s := s.right
  write s xs := {s with right:=xs}
  contents s := by simp [Store.contents]
  written s xs := by
    funext i
    apply Store.byRegister _ _ _ _ _ _ _ _ _ i <;> simp +decide [Store.contents,Stacks.set]

def tokens : Field Unit where
  reg := 7
  encode := fun _ => Symbol.tick
  decode := tickCode
  inverse _ := rfl
  vals s := List.replicate s.remaining ()
  write s xs := {s with remaining:=xs.length}
  contents s := by simp [Store.contents,map_ticks]
  written s xs := by
    funext i
    apply Store.byRegister _ _ _ _ _ _ _ _ _ i <;> simp +decide [Store.contents,Stacks.set,map_ticks]

end DiceReduction.BoardStack
