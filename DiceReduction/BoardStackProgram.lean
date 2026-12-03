import DiceReduction.BoardStackOps

namespace DiceReduction.BoardStack
open Cook.Tape.Stacks Cmd DiceSwitch

local infixl:55 " >>>= " => Cmd.bind

def readCount (dst : Field Unit) : Cmd Unit :=
  .loop (fun _ : Unit => mustRead stream >>>= fun bit =>
    if bit then .write dst () >>>= fun _ => .give (.inl ()) else .give (.inr ())) ()

def nonempty (f : Field Unit) : Cmd Unit :=
  peek f >>>= fun x => if x.isSome then .give () else .fail

def readDigit : Cmd Digit :=
  .loop (fun d : Digit => mustRead stream >>>= fun bit =>
    if bit then
      if small : d.val+1<7 then .give (.inl ⟨d.val+1,small⟩) else .fail
    else if 0<d.val then .give (.inr d) else .fail) 0

def readRowCells (first : Bool) : Cmd Unit :=
  .loop (fun atLeft : Bool => .read scratch >>>= fun
    | none => .give (.inr ())
    | some () => .write columns () >>>= fun _ =>
      readDigit >>>= fun d =>
      peek scratch >>>= fun more =>
      .write before ⟨atLeft,more.isNone,d⟩ >>>= fun _ =>
      .write tokens () >>>= fun _ => .give (.inl false)) first

def readRows : Cmd Unit :=
  .loop (fun _ : Unit => .read rows >>>= fun
    | none => .give (.inr ())
    | some () => transfer columns scratch >>>= fun _ =>
      readRowCells true >>>= fun _ => .give (.inl ())) ()

def finishedInput : Cmd Unit := .read stream >>>= fun
  | none => .give () | some _ => .fail

/-- Check both header fields, all digits, the number of rows and columns, and
end of input. Two flags record which horizontal moves cross a row boundary. -/
def loadBoard : Cmd Unit :=
  transfer rawInput stream >>>= fun _ =>
  readCount rows >>>= fun _ => nonempty rows >>>= fun _ =>
  readCount columns >>>= fun _ => nonempty columns >>>= fun _ =>
  readRows >>>= fun _ => finishedInput >>>= fun _ => transfer before after

def shiftOne (src dst : Field Cell) : Cmd Unit :=
  mustRead src >>>= fun c => .write dst c

def chooseCursor : Cmd Unit :=
  .loop (fun _ : Unit => .toss >>>= fun go =>
    if go then shiftOne after before >>>= fun _ => .give (.inl ()) else .give (.inr ())) ()

def shiftWidth (src dst : Field Cell) : Cmd Unit :=
  .loop (fun _ : Unit => .read columns >>>= fun
    | none => .give (.inr ())
    | some () => shiftOne src dst >>>= fun _ =>
      .write scratch () >>>= fun _ => .give (.inl ())) () >>>= fun _ =>
  transfer scratch columns

def move (d : RollDir) (c : Cell) : Cmd Unit := match d with
  | .north => shiftWidth before after
  | .south => shiftWidth after before
  | .west => if c.first then .fail else shiftOne before after
  | .east => if c.last then .fail else shiftOne after before

def dirs : List RollDir := [.north,.east,.south,.west]
instance : Listed RollDir := ⟨⟨dirs,fun d => by cases d <;> simp [dirs]⟩⟩

def choosePose : Cmd (Fin 24) := chooseFrom (List.finRange 24)

def touch (p : InitialFaces) (q : Fin 24) : Cmd (Cell × Bool) :=
  mustRead after >>>= fun c =>
  if 0<c.digit.val ∧ c.digit.val=p.digit (pose q).top then
    .write after {c with digit:=0} >>>= fun _ =>
    mustRead tokens >>>= fun _ =>
    peek tokens >>>= fun remaining => .give (c,remaining.isNone)
  else .fail

def chooseMove (q : Fin 24) (c : Cell) : Cmd (Fin 24) :=
  chooseFrom dirs >>>= fun d => move d c >>>= fun _ =>
  choosePose >>>= fun z => if d.roll (pose q)=pose z then .give z else .fail

def walkBody (p : InitialFaces) (q : Fin 24) : Cmd ((Fin 24)⊕Unit) :=
  touch p q >>>= fun (c,done) =>
    if done then .give (.inr ()) else chooseMove q c >>>= fun z => .give (.inl z)

def solve (p : InitialFaces) (fixed : Bool) : Cmd Unit :=
  loadBoard >>>= fun _ =>
    if fixed then .loop (walkBody p) 0 else
      chooseCursor >>>= fun _ => choosePose >>>= fun q => .loop (walkBody p) q

end DiceReduction.BoardStack
