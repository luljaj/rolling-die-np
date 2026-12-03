import DiceReduction.PlaneBitCompilerScan
import DiceReduction.PlaneBitCompilerFrame

namespace DiceReduction.Plane.BitCompiler
open Cook Cook.Bit Cook.Bit.DRoutine Cook.Tape.Stacks Encoding

namespace Words

abbrev physical (k : Nat) := k+2
def reg (i : Fin k) : Fin (physical k) := i.succ.succ
def view (m : Mem k) : Mem (physical k) := Fin.cases [] (Fin.cases [] m)

@[simp] theorem view_reg (m : Mem k) (i : Fin k) : view m (reg i) = m i := rfl
@[simp] theorem view_zero (m : Mem k) : view m 0 = [] := rfl
@[simp] theorem view_one (m : Mem k) : view m 1 = [] := rfl

private theorem reg_ne (i : Fin k) : reg i ≠ 0 ∧ reg i ≠ 1 := by
  constructor <;> intro h <;> have eqv := congrArg Fin.val h
  · change i.val+2=0 at eqv; omega
  · change i.val+2=1 at eqv; omega

private theorem reg_inj (i j : Fin k) (h : reg i = reg j) : i = j :=
  Fin.succ_inj.mp (Fin.succ_inj.mp h)

theorem view_set (m : Mem k) (i : Fin k) (ys : Bits) :
    mset (view m) (reg i) ys = view (mset m i ys) := by
  funext j
  refine Fin.cases (by simp [(reg_ne i).1.symm]) (Fin.cases ?_ ?_) j
  · change mset (view m) (reg i) ys 1 = []
    simp [(reg_ne i).2.symm]
  · intro a
    change mset (view m) (reg i) ys (reg a) = mset m i ys a
    by_cases h : a = i
    · subst a; simp
    · simp [h,show reg a ≠ reg i from fun eq => h (reg_inj a i eq)]

/-- Each logical bit-word register occupies a Boolean stack. Two further stacks
are reserved for comparisons and nondestructive copying. -/
structure Op (k : Nat) (A : Type) where
  code : DRoutine (physical k) A
  eval : Mem k → A × Mem k
  cost : Mem k → Nat
  pre : Mem k → Prop := fun _ => True
  run : ∀ m, pre m → code.Within (view m) (cost m) (eval m).1 (view (eval m).2)

namespace Op

def pure (a : A) : Op k A where
  code := DRoutine.pure a
  eval m := (a,m)
  cost _ := 1
  run _ _ := within_pure _ _

def bind [Listed A] (p : Op k A) (f : A → Op k B) : Op k B where
  code := p.code.bind (fun a => (f a).code)
  eval m := let (a,v) := p.eval m; (f a).eval v
  cost m := p.cost m + (f (p.eval m).1).cost (p.eval m).2
  pre m := p.pre m ∧ (f (p.eval m).1).pre (p.eval m).2
  run m h := Within.bind (f := fun a => (f a).code) (p.run m h.1) ((f _).run _ h.2)

def seq (p : Op k Unit) (q : Op k B) := p.bind (fun _ => q)

def clear (i : Fin k) : Op k Unit where
  code := clearStack (reg i)
  eval m := ((),mset m i [])
  cost m := 3*(m i).length+2
  run m _ := by simpa only [view_reg, view_set] using within_clearStack (reg i) (view m)

def putBit (i : Fin k) (b : Bool) : Op k Unit where
  code := push (reg i) b
  eval m := ((),mset m i (b::m i))
  cost _ := 1
  run m _ := by simpa only [view_reg,view_set] using within_push (reg i) b (view m)

def getBit (i : Fin k) : Op k (Option Bool) where
  code := pop (reg i)
  eval m := ((m i).head?,mset m i (m i).tail)
  cost _ := 1
  run m _ := by simpa only [view_reg,view_set] using within_pop (reg i) (view m)

def copy (s d : Fin k) (ne : s ≠ d) : Op k Unit where
  code := copyAll (reg s) (reg d) 0
  eval m := ((),mset m d (m s ++ m d))
  cost m := 7*(m s).length+4
  run m _ := by
    have h := within_copyAll (src:=reg s) (dst:=reg d) (tmp:=0) (fun eq => ne (reg_inj s d eq))
      (reg_ne s).1 (reg_ne d).1 (view m) rfl
    simpa only [view_reg,view_set] using h

def move (s d : Fin k) (ne : s ≠ d) : Op k Unit where
  code := moveAll (reg s) (reg d)
  eval m := ((),mset (mset m s []) d ((m s).reverse ++ m d))
  cost m := 3*(m s).length+2
  run m _ := by
    have h := within_moveAll (src:=reg s) (dst:=reg d) (fun eq => ne (reg_inj s d eq)) (view m)
    simpa only [view_reg,view_set] using h

def equalLen (s d : Fin k) (ne : s ≠ d) : Op k Bool where
  code := eqLen (reg s) (reg d) 0 1
  eval m := (decide ((m s).length = (m d).length),m)
  cost m := 11*(m s).length+11
  run m _ := by
    have h := within_eqLen (s1:=reg s) (s2:=reg d) (tmp1:=0) (tmp2:=1)
      (fun eq => ne (reg_inj s d eq)) (reg_ne s).1 (reg_ne s).2 (reg_ne d).1 (reg_ne d).2
      (by intro h; have h' := congrArg Fin.val h; contradiction)
      (view m) rfl rfl
    simpa only [view_reg] using h

def record {enc : A → Bits} (reader : Reader A) (s d : Fin k)
    (scanner : Scanner (reg s) (reg d) enc) : Op k Unit where
  code := scanner.code
  eval m := match reader (m s) with
    | none => ((),m)
    | some (a,tail) => ((),advance m s d tail (enc a))
  cost m := match reader (m s) with
    | none => 0
    | some (a,_) => scanner.rate*((enc a).length+1)
  pre m := ∃ a tail, reader (m s) = some (a,tail) ∧ m s = enc a ++ tail
  run m h := by
    obtain ⟨a,t,hr,hin⟩ := h
    have run := scanner.run a t (view m) hin
    simp only [hr,advance,view_set,view_reg] at run ⊢
    exact run

def unaryTo (s d : Fin k) (ne : s ≠ d) :=
  record readUnary s d (Scanner.nat _ _ (fun eq => ne (reg_inj s d eq)))

theorem unary_run (s d : Fin k) (ne : s ≠ d) (a : Nat) (tail : Bits) (m : Mem k)
    (hm : m s = unary a ++ tail) :
    (unaryTo s d ne).pre m ∧ (unaryTo s d ne).eval m = ((),advance m s d tail (unary a)) ∧
    (unaryTo s d ne).cost m = 4*((unary a).length+1) := by
  simp [unaryTo,record,hm,Scanner.nat]
  exact ⟨a,tail,⟨rfl,rfl⟩,rfl⟩

end Op
end Words
end DiceReduction.Plane.BitCompiler
