import DiceReduction.VerifierMachine
import DiceReduction.Printer

namespace DiceReduction.Printer
open Strip Verifier

/-- Walk backwards through row-major indices, consing each result.
    The band search advances its list pointer one gate per transition. -/
inductive DrawState
  | height (left : List Gate) (h : Nat)
  | cell (remaining : Nat) (out : List Nat)
  | scan (index : Nat) (out : List Nat) (left : List Gate) (localRow col : Nat)

def drawStep (w : Nat) (gs : List Gate) : Transition DrawState (List Nat)
  | .height [] h => .inr (.cell (h*w) [])
  | .height (g::left) h => .inr (.height left (h+span g))
  | .cell 0 out => .inl out
  | .cell (i+1) out =>
    let y := i/w
    let x := i%w
    if q : y<10 ∧ x<6 then .inr (.cell i ((frameDigit ⟨y,q.1⟩ ⟨x,q.2⟩).val::out))
    else if y<12 then .inr (.cell i ((bg y x).val::out))
    else .inr (.scan i out gs (y-12) x)
  | .scan i out [] y x => .inr (.cell i ((bg y x).val::out))
  | .scan i out (g::left) y x =>
    if y<span g then .inr (.cell i ((bandDigit w g y x).val::out))
    else .inr (.scan i out left (y-span g) x)

private theorem scan_exec {w gs i out target} (left : List Gate) (y x n : Nat)
    (next : Executes (drawStep w gs) (.cell i ((bodyDigit w left y x).val::out)) n target) :
    ∃ t ≤ n+left.length+1, Executes (drawStep w gs) (.scan i out left y x) t target := by
  induction left generalizing y with
  | nil => exact ⟨n+1,by simp,.more rfl next⟩
  | cons g more ih =>
    by_cases early : y<span g
    · simp [bodyDigit,early] at next
      exact ⟨n+1,by simp,.more (by simp [drawStep,early]) next⟩
    · simp [bodyDigit,early] at next
      obtain ⟨t,ht,rec⟩ := ih (y-span g) next
      exact ⟨t+1,by simp; omega,.more (by simp [drawStep,early]) rec⟩

def drawn (w : Nat) (gs : List Gate) (n : Nat) : List Nat :=
  (List.range n).map fun i => (printed w gs (i/w) (i%w)).val

private theorem cells_exec (w : Nat) (gs : List Gate) (n : Nat) (out : List Nat) :
    ∃ t ≤ n*(gs.length+2)+1, Executes (drawStep w gs) (.cell n out) t (drawn w gs n ++ out) := by
  induction n generalizing out with
  | zero => exact ⟨1,by simp,.done rfl⟩
  | succ i ih =>
    let d := (printed w gs (i/w) (i%w)).val
    have total : drawn w gs (i+1)++out=drawn w gs i++d::out := by simp [drawn,List.range_succ,d]
    rw [total]
    obtain ⟨t,ht,next⟩ := ih (d::out)
    have room : (i+1)*(gs.length+2)+1=i*(gs.length+2)+gs.length+3 := by rw [Nat.succ_mul]; omega
    rw [room]
    by_cases frame : i/w<10 ∧ i%w<6
    · exact ⟨t+1,by omega,.more (by simp [drawStep,d,printed,frame]) next⟩
    by_cases top : i/w<12
    · exact ⟨t+1,by omega,.more (by simp [drawStep,d,printed,frame,top]) next⟩
    obtain ⟨time,bound,run⟩ := scan_exec (w:=w) (target:=drawn w gs i++d::out)
      gs (i/w-12) (i%w) t (by simpa only [d,printed,dif_neg frame,if_neg top] using next)
    exact ⟨time+1,by omega,.more (by simp [drawStep,frame,top]) run⟩

private theorem height_exec (w : Nat) (gs left : List Gate) (h : Nat) :
    let n := (h+spanSum left)*w
    ∃ t ≤ n*(gs.length+2)+left.length+2,
      Executes (drawStep w gs) (.height left h) t (drawn w gs n) := by
  dsimp only
  induction left generalizing h with
  | nil =>
    obtain ⟨t,bound,exec⟩ := cells_exec w gs (h*w) []
    simp at exec
    exact ⟨t+1,by simp [spanSum]; omega,.more rfl (by simpa [spanSum] using exec)⟩
  | cons g left ih =>
    obtain ⟨t,bnd,exec⟩ := ih (h+span g)
    have eq : spanSum (g::left)=span g+spanSum left := rfl
    exact ⟨t+1,by simp [eq,Nat.add_assoc] at bnd ⊢; omega,
      .more rfl (by simpa [eq,Nat.add_assoc] using exec)⟩

theorem render_exec (w : Nat) (wp : 0<w) (gs : List Gate) :
    ∃ t ≤ ((13+spanSum gs)*w)*(gs.length+2)+gs.length+2,
      Executes (drawStep w gs) (.height gs 13) t (render w wp gs).digits := by
  have eq : drawn w gs ((13+spanSum gs)*w)=(render w wp gs).digits := by
    apply List.ext_getElem
    · simp [drawn,render,rectangle]
    · intro i hi hj
      simp [drawn,render,rectangle]
  rw [← eq]
  exact height_exec w gs gs 13

end DiceReduction.Printer
