import DiceReduction.VerifierMachine
import DiceReduction.SwitchBoardRoute

namespace DiceReduction.Verifier
open Encoding DiceSwitch

/-- Three registers. The digit register is a pointer to a list of words. -/
structure Grid where
  height : Nat
  width : Nat
  ds : List Nat

def Grid.ofBoard (b : Board) : Grid := ⟨b.height,b.width,b.digits⟩

def goodDigit (v : Nat) : Bool := decide (1 ≤ v ∧ v ≤ 6)
def inGrid (g : Grid) (v : Visit) : Bool := v.square.1 < g.height && v.square.2 < g.width
def offset (g : Grid) (v : Visit) := v.square.1*g.width + v.square.2
def top (v : Visit) := (pose v.orientation).top
def prevOK (p : Option Visit) (v : Visit) : Bool := match p with
  | none => true
  | some u => decide (LegalMove u v)

/-- The semantic reference specification. The small-step checker implements
    every variable-length lookup and duplicate test by its own pointer loop. -/
def goodVisit (g : Grid) (v : Visit) : Prop :=
  inGrid g v = true ∧ g.ds[offset g v]? = some (top v)

def rollsFrom : Option Visit → List Visit → Prop
  | _, [] => True
  | p, v::vs => prevOK p v = true ∧ rollsFrom (some v) vs

def good (g : Grid) : Option Visit → List Square → Nat → List Visit → Bool
  | _, _, left, [] => left == 0
  | _, _, 0, _::_ => false
  | p, seen, left+1, v::vs =>
    inGrid g v && prevOK p v && g.ds[offset g v]? == some (top v) &&
    !seen.contains v.square && good g (some v) (v.square::seen) left vs

/-- All the phases below have a fixed number of word or pointer registers.
Each case of checkStep inspects a bounded number of cons cells. The seek and
duplicate loops avoid constant-time assumptions about random list access. -/
inductive CheckState
  | init (board : List Nat) (vs : List Visit)
  | board (g : Grid) (todo : List Nat) (remaining : Nat) (vs : List Visit)
  | visits (g : Grid) (prev : Option Visit) (seen : List Square) (left : Nat) (vs : List Visit)
  | seek (g : Grid) (v : Visit) (seen : List Square) (left : Nat) (vs : List Visit)
      (digits : List Nat) (skip : Nat)
  | dup (g : Grid) (v : Visit) (seen : List Square) (left : Nat) (vs : List Visit)
      (remaining : List Square)

def checkStep : Transition CheckState Bool
  | .init (h::w::ds) vs =>
    if 0 < h ∧ 0 < w then .inr (.board ⟨h,w,ds⟩ ds (h*w) vs) else .inl false
  | .init _ _ => .inl false
  | .board g [] n vs =>
    if n = 0 then .inr (.visits g none [] (g.height*g.width) vs) else .inl false
  | .board _ (_::_) 0 _ => .inl false
  | .board g (v::ds) (k+1) vs =>
    if goodDigit v then .inr (.board g ds k vs) else .inl false
  | .visits _ _ _ n [] => .inl (n == 0)
  | .visits _ _ _ 0 (_::_) => .inl false
  | .visits g p seen (k+1) (v::vs) =>
    if inGrid g v && prevOK p v then .inr (.seek g v seen k vs g.ds (offset g v))
    else .inl false
  | .seek _ _ _ _ _ [] _ => .inl false
  | .seek g v seen k vs (d::_) 0 =>
    if d = top v then .inr (.dup g v seen k vs seen) else .inl false
  | .seek g v seen k vs (_::ds) (j+1) => .inr (.seek g v seen k vs ds j)
  | .dup g v seen k vs [] => .inr (.visits g (some v) (v.square::seen) k vs)
  | .dup g v seen k vs (p::ps) =>
    if p = v.square then .inl false else .inr (.dup g v seen k vs ps)

def meaning : CheckState → Bool
  | .init (h::w::ds) vs => decide (0<h ∧ 0<w) && (ds.length == h*w) &&
      ds.all goodDigit && good ⟨h,w,ds⟩ none [] (h*w) vs
  | .init _ _ => false
  | .board g todo n vs => (todo.length == n) && todo.all goodDigit &&
      good g none [] (g.height*g.width) vs
  | .visits g p seen left vs => good g p seen left vs
  | .seek g v seen k vs ds j => (ds[j]? == some (top v)) && !seen.contains v.square &&
      good g (some v) (v.square::seen) k vs
  | .dup g v seen k vs ps => !ps.contains v.square && good g (some v) (v.square::seen) k vs

theorem step_meaning (s : CheckState) :
    (match checkStep s with | .inl b => b | .inr t => meaning t) = meaning s := by
  cases s with
  | init bs vs =>
    cases bs with
    | nil => rfl
    | cons h t => cases t with
      | nil => rfl
      | cons w ds =>
        by_cases pos : 0<h ∧ 0<w <;> simp [checkStep,meaning,pos]
  | board g todo n vs =>
    cases todo with
    | nil => cases n <;> simp [checkStep,meaning]
    | cons d ds =>
      cases n with
      | zero => simp [checkStep,meaning]
      | succ k =>
        cases valid : goodDigit d <;> simp [checkStep,meaning,valid,Bool.and_assoc]
  | visits g p seen left vs =>
    cases vs with
    | nil => cases left <;> rfl
    | cons v vs => cases left with
      | zero => rfl
      | succ k =>
        cases hi : inGrid g v <;> cases hp : prevOK p v <;>
          simp [checkStep,good,meaning,hi,hp,Bool.and_assoc]
  | seek g v seen k vs ds j =>
    cases ds with
    | nil => simp [checkStep,meaning]
    | cons d ds =>
      cases j with
      | zero => by_cases eq : d=top v <;> simp [checkStep,meaning,eq]
      | succ j => rfl
  | dup g v seen k vs ps =>
    cases ps with
    | nil => simp [checkStep,meaning]
    | cons p ps =>
      by_cases eq : p=v.square
      · simp [checkStep,meaning,eq,List.contains_cons]
      · have rev := Ne.symm eq
        simp [checkStep,meaning,eq,rev,List.contains_cons]

theorem accepted_meaning {s : CheckState} (h : run checkStep fuel s = some true) :
    meaning s = true := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ n ih =>
    have spec := step_meaning s
    cases ht : checkStep s with
    | inl b => simpa [run,ht,←spec] using h
    | inr next =>
      simp [ht] at spec
      rw [←spec]
      exact ih (by simpa [run,ht] using h)

theorem good_iff (g : Grid) (p : Option Visit) (seen : List Square) (left : Nat) (vs : List Visit) :
    good g p seen left vs = true ↔
    vs.length = left ∧ (vs.map Visit.square).Nodup ∧
      (∀ v ∈ vs, v.square ∉ seen ∧ goodVisit g v) ∧ rollsFrom p vs := by
  induction vs generalizing p seen left with
  | nil => cases left <;> simp [good,rollsFrom]
  | cons v vs ih =>
    cases left with
    | zero => simp [good]
    | succ k =>
      have fresh : seen.contains v.square = false ↔ v.square ∉ seen := by
        exact Bool.eq_false_iff.trans (not_congr List.contains_iff_mem)
      simp only [good, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        fresh, ih, List.length_cons,Nat.succ.injEq,List.map_cons,
        List.nodup_cons, rollsFrom]
      constructor
      · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,l,nd,all,m⟩
        refine ⟨l,⟨?_,nd⟩,?_,b,m⟩
        · rintro mem
          obtain ⟨z,hz,eq⟩ := List.mem_map.mp mem
          exact (all z hz).1 (List.mem_cons.mpr (.inl eq))
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨d,a,c⟩
          · exact ⟨fun h => (all z hz).1 (List.mem_cons_of_mem _ h),(all z hz).2⟩
      · rintro ⟨l,⟨distinct,nd⟩,all,b,m⟩
        obtain ⟨d,a,c⟩ := all v List.mem_cons_self
        refine ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,l,nd,?_,m⟩
        intro z hz
        obtain ⟨absent,valid⟩ := all z (List.mem_cons_of_mem _ hz)
        refine ⟨?_,valid⟩
        intro h
        rcases List.mem_cons.mp h with eq | h
        · exact distinct (List.mem_map.mpr ⟨z,hz,eq⟩)
        · exact absent h

private theorem rolls_cons (v : Visit) (vs : List Visit) :
    rollsFrom (some v) vs ↔ Consecutive LegalMove (v::vs) := by
  induction vs generalizing v with
  | nil => rfl
  | cons u us ih => simp [rollsFrom,Consecutive,prevOK,ih]

theorem rolls_none (vs : List Visit) : rollsFrom none vs ↔ Consecutive LegalMove vs := by
  cases vs with
  | nil => rfl
  | cons v vs => simp [rollsFrom,prevOK,rolls_cons]

theorem perm_of_nodup_subset_length {α : Type} [DecidableEq α] {xs ys : List α}
    (distinct : xs.Nodup) (subset : xs ⊆ ys) (eq : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => simpa using eq.symm
  | cons x xs ih =>
    have hx := subset List.mem_cons_self
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨hx,ih (List.nodup_cons.mp distinct).2 ?_ ?_⟩
    · intro y hy
      have ne : y ≠ x := by rintro rfl; exact (List.nodup_cons.mp distinct).1 hy
      exact (List.mem_erase_of_ne ne).mpr (subset (List.mem_cons_of_mem _ hy))
    · simp [List.length_erase_of_mem hx]
      simp at eq
      omega

private theorem goodVisit_iff (b : Board) (v : Visit) : goodVisit (Grid.ofBoard b) v ↔
    b.inside v.square ∧ (pose v.orientation).top = b.label v.square := by
  unfold goodVisit Grid.ofBoard inGrid offset top Board.inside Board.label
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  by_cases h : v.square.1 < b.height ∧ v.square.2 < b.width
  · have bound : v.square.1*b.width + v.square.2 < b.digits.length := by
      rw [b.size_eq]
      calc
        _ < v.square.1*b.width + b.width := Nat.add_lt_add_left h.2 _
        _ = (v.square.1+1)*b.width := (Nat.succ_mul ..).symm
        _ ≤ _ := Nat.mul_le_mul_right _ h.1
    simp [h,List.getElem?_eq_getElem bound,eq_comm]
  · simp [h]

theorem core_correct (b : Board) (vs : List Visit) :
    good (Grid.ofBoard b) none [] (b.height*b.width) vs = true ↔ Route b vs := by
  rw [good_iff,rolls_none]
  constructor
  · rintro ⟨size, nd, items, moves⟩
    have each (v : Visit) (hv : v∈vs) := (goodVisit_iff b v).mp (items v hv).2
    refine ⟨perm_of_nodup_subset_length nd ?_ (by simpa [b.squares_length] using size),fun v hv => (each v hv).2,moves⟩
    intro sq mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    exact (b.mem_squares _).mpr (each v hv).1
  · intro r
    refine ⟨r.length_eq.trans b.size_eq,r.squares.nodup_iff.mpr b.squares_nodup,?_,r.moves⟩
    intro v hv
    exact ⟨by simp,(goodVisit_iff _ _).mpr ⟨r.inside hv,r.labels v hv⟩⟩

end DiceReduction.Verifier
