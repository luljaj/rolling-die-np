import DiceReduction.PlaneBitCompilerWorkspace

namespace DiceReduction.Plane.BitCompiler.SweepMachine
open Cook Cook.Bit Encoding Words

structure Registers where
  tableCursor : Bits := []
  pinValue : Bits := []
  firstValue : Bits := []
  secondValue : Bits := []
  mateValue : Bits := []
  pairs : Bits := []
  ends : Bits := []
  todo : Bits := []
  diskCursor : Bits := []
  diskTmp : Bits := []
  diskIndex : Bits := []
  offset : Bits := []
  endCursor : Bits := []
  endPrefix : Bits := []
  diskPrefix : Bits := []
  output : Bits := []
  work : Bits := []
  work2 : Bits := []
  work3 : Bits := []
  work4 : Bits := []

def Registers.store (s : Registers) : Store := fun ⟨i,hi⟩ => match i with
  | 0 => s.tableCursor
  | 1 => s.pinValue
  | 2 => s.firstValue
  | 3 => s.secondValue
  | 4 => s.mateValue
  | 5 => s.pairs
  | 6 => s.ends
  | 7 => s.todo
  | 8 => s.diskCursor
  | 9 => s.diskTmp
  | 10 => s.diskIndex
  | 11 => s.offset
  | 12 => s.endCursor
  | 13 => s.endPrefix
  | 14 => s.diskPrefix
  | 15 => s.output
  | 16 => s.work
  | 17 => s.work2
  | 18 => s.work3
  | 19 => s.work4
  | _+20 => False.elim (by change _ < 20 at hi; omega)

@[simp] theorem get_tableCursor (s : Registers) : s.store tableCursor = s.tableCursor := rfl
@[simp] theorem set_tableCursor (s : Registers) (bs : Bits) :
    mset s.store tableCursor bs = ({s with tableCursor := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_pinValue (s : Registers) : s.store pinValue = s.pinValue := rfl
@[simp] theorem set_pinValue (s : Registers) (bs : Bits) :
    mset s.store pinValue bs = ({s with pinValue := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_firstValue (s : Registers) : s.store firstValue = s.firstValue := rfl
@[simp] theorem set_firstValue (s : Registers) (bs : Bits) :
    mset s.store firstValue bs = ({s with firstValue := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_secondValue (s : Registers) : s.store secondValue = s.secondValue := rfl
@[simp] theorem set_secondValue (s : Registers) (bs : Bits) :
    mset s.store secondValue bs = ({s with secondValue := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_mateValue (s : Registers) : s.store mateValue = s.mateValue := rfl
@[simp] theorem set_mateValue (s : Registers) (bs : Bits) :
    mset s.store mateValue bs = ({s with mateValue := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_pairs (s : Registers) : s.store pairs = s.pairs := rfl
@[simp] theorem set_pairs (s : Registers) (bs : Bits) :
    mset s.store pairs bs = ({s with pairs := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_ends (s : Registers) : s.store ends = s.ends := rfl
@[simp] theorem set_ends (s : Registers) (bs : Bits) :
    mset s.store ends bs = ({s with ends := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_todo (s : Registers) : s.store todo = s.todo := rfl
@[simp] theorem set_todo (s : Registers) (bs : Bits) :
    mset s.store todo bs = ({s with todo := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_diskCursor (s : Registers) : s.store diskCursor = s.diskCursor := rfl
@[simp] theorem set_diskCursor (s : Registers) (bs : Bits) :
    mset s.store diskCursor bs = ({s with diskCursor := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_diskTmp (s : Registers) : s.store diskTmp = s.diskTmp := rfl
@[simp] theorem set_diskTmp (s : Registers) (bs : Bits) :
    mset s.store diskTmp bs = ({s with diskTmp := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_diskIndex (s : Registers) : s.store diskIndex = s.diskIndex := rfl
@[simp] theorem set_diskIndex (s : Registers) (bs : Bits) :
    mset s.store diskIndex bs = ({s with diskIndex := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_offset (s : Registers) : s.store offset = s.offset := rfl
@[simp] theorem set_offset (s : Registers) (bs : Bits) :
    mset s.store offset bs = ({s with offset := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_endCursor (s : Registers) : s.store endCursor = s.endCursor := rfl
@[simp] theorem set_endCursor (s : Registers) (bs : Bits) :
    mset s.store endCursor bs = ({s with endCursor := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_endPrefix (s : Registers) : s.store endPrefix = s.endPrefix := rfl
@[simp] theorem set_endPrefix (s : Registers) (bs : Bits) :
    mset s.store endPrefix bs = ({s with endPrefix := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_diskPrefix (s : Registers) : s.store diskPrefix = s.diskPrefix := rfl
@[simp] theorem set_diskPrefix (s : Registers) (bs : Bits) :
    mset s.store diskPrefix bs = ({s with diskPrefix := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_output (s : Registers) : s.store output = s.output := rfl
@[simp] theorem set_output (s : Registers) (bs : Bits) :
    mset s.store output bs = ({s with output := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_work (s : Registers) : s.store work = s.work := rfl
@[simp] theorem set_work (s : Registers) (bs : Bits) :
    mset s.store work bs = ({s with work := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_work2 (s : Registers) : s.store work2 = s.work2 := rfl
@[simp] theorem set_work2 (s : Registers) (bs : Bits) :
    mset s.store work2 bs = ({s with work2 := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_work3 (s : Registers) : s.store work3 = s.work3 := rfl
@[simp] theorem set_work3 (s : Registers) (bs : Bits) :
    mset s.store work3 bs = ({s with work3 := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

@[simp] theorem get_work4 (s : Registers) : s.store work4 = s.work4 := rfl
@[simp] theorem set_work4 (s : Registers) (bs : Bits) :
    mset s.store work4 bs = ({s with work4 := bs} : Registers).store := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _+20 => change _ < 20 at hi; omega

end DiceReduction.Plane.BitCompiler.SweepMachine
