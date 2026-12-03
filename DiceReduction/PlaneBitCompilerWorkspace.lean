import DiceReduction.PlaneBitCompilerDiskCursor
import DiceReduction.PlaneBitCompilerEvents

namespace DiceReduction.Plane.BitCompiler
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Words

namespace SweepMachine

abbrev K := 20
abbrev Store := Mem K
abbrev Routine (A : Type) := DRoutine (physical K) A
abbrev tableCursor : Fin K := 0
abbrev pinValue : Fin K := 1
abbrev firstValue : Fin K := 2
abbrev secondValue : Fin K := 3
abbrev mateValue : Fin K := 4
abbrev pairs : Fin K := 5
abbrev ends : Fin K := 6
abbrev todo : Fin K := 7
abbrev diskCursor : Fin K := 8
abbrev diskTmp : Fin K := 9
abbrev diskIndex : Fin K := 10
abbrev offset : Fin K := 11
abbrev endCursor : Fin K := 12
abbrev endPrefix : Fin K := 13
abbrev diskPrefix : Fin K := 14
abbrev output : Fin K := 15
abbrev work : Fin K := 16
abbrev work2 : Fin K := 17
abbrev work3 : Fin K := 18
abbrev work4 : Fin K := 19

def probe : DiskCursor K := ⟨⟨diskCursor,mateValue,diskTmp,by decide,by decide,by decide⟩,
  diskIndex,by decide,by decide,by decide⟩

def emit : EmitRegs (physical K) := ⟨reg offset,reg output,reg work,by decide,by decide,by decide⟩

private def sub (i : Fin 7) : Fin (physical K) := i.castLE (by decide)

private def back (i : Fin (physical K)) : Option (Fin 7) :=
  if h : i.val < 7 then some ⟨i.val,h⟩ else none

private def frame (m : Store) := select sub back (by intro i; simp [sub,back,i.isLt])
  (by intro j i h; unfold back at h; split at h <;> simp_all [sub]; cases h; rfl) (view m)

def lookupMate (dir : Bool) : Routine Unit := liftRoutine sub (MateMachine.lookup dir)

theorem mate_run (dir : Bool) (table : List (Nat × Nat)) (n N : Nat) (m : Store)
    (src : m tableCursor = encodeList encodePair table) (q : m pinValue = (unary n).reverse)
    (a : m firstValue = []) (b : m secondValue = []) (o : m mateValue = [])
    (hn : n ≤ N) (hlt : (encodeList encodePair table).length ≤ N) :
    (lookupMate dir).Within (view m) ((table.length+1)*(60*N+102)) ()
      (view (mset (mset m tableCursor []) mateValue (unary (neighbor dir n table)).reverse)) := by
  have inner := MateMachine.lookup_run dir table n N hn hlt
  have run := lift_within (frame m) _ inner
  have start : (frame m).bank (MateMachine.ready table n) = view m := by
    funext ⟨j,hj⟩
    match j with
    | 0 | 1 => rfl
    | 2 => exact src.symm
    | 3 => exact q.symm
    | 4 => exact a.symm
    | 5 => exact b.symm
    | 6 => exact o.symm
    | j+7 =>
      change (match back ⟨j+7,hj⟩ with | some i => MateMachine.ready table n i | none => view m ⟨j+7,hj⟩) = _
      simp [back,show ¬j+7<7 by omega]
  have final : (frame m).bank (MateMachine.done n (neighbor dir n table)) =
      view (mset (mset m tableCursor []) mateValue (unary (neighbor dir n table)).reverse) := by
    funext ⟨j,hj⟩
    match j with
    | 0 | 1 | 2 | 6 => rfl
    | 3 => exact q.symm
    | 4 => exact a.symm
    | 5 => exact b.symm
    | j+7 =>
      change (match back ⟨j+7,hj⟩ with | some i => MateMachine.done n (neighbor dir n table) i | none => view m ⟨j+7,hj⟩) =
        mset (mset m tableCursor []) mateValue (unary (neighbor dir n table)).reverse ⟨j+5,by change j+7<22 at hj; change j+5<20; omega⟩
      have ha : (⟨j+5,by change j+7<22 at hj; change j+5<20; omega⟩ : Fin K) ≠ mateValue := by intro h; have eq := congrArg Fin.val h; change j+5=4 at eq; omega
      have hb : (⟨j+5,by change j+7<22 at hj; change j+5<20; omega⟩ : Fin K) ≠ tableCursor := by intro h; have eq := congrArg Fin.val h; change j+5=0 at eq; omega
      simp [back,ha,hb,show ¬j+7<7 by omega]
      rfl
  rw [start,final] at run
  exact run

end SweepMachine
end DiceReduction.Plane.BitCompiler
