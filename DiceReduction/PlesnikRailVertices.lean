import DiceReduction.PlesnikPlaneSpine
import DiceReduction.PlesnikNumbering

namespace DiceReduction.Plesnik.Layout
open Station

/-- The ordinary vertices retained by a rail disk after contracting the
spoke subdivision points. Each signed variable has its own double station. -/
inductive RailVertex (F : Formula n)
  | clause (i : Fin F.length) (cell : Fin 24)
  | relay (j : Fin (columns F)) (o : Occurrence F) (endpoint : Fin 2)
  | variable (x : Fin n) (positive : Bool) (endpoint : Fin 2)
  | spare (positive : Bool) (endpoint : Fin 2)
deriving DecidableEq

def readLine {V W : Type} : (k : Nat) → Line V W k → (Fin k × V) ⊕ W
  | 0,w=>.inr w
  | _+1,.inl v=>.inl (0,v)
  | k+1,.inr w=>match readLine k w with | .inl (i,v)=>.inl (i.succ,v) | .inr z=>.inr z

theorem read_cell {V W} (k) (i : Fin k) (v : V) :
    readLine (W:=W) k (atCell k i v)=.inl (i,v) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih => exact Fin.cases rfl (fun j=>by simp [atCell,readLine,ih]) i

theorem read_tail {V W} (k) (w : W) : readLine (V:=V) k (atTail k w)=.inr w := by
  induction k with | zero=>rfl | succ k ih=>simp [atTail,readLine,ih]

def emitLine {V W} (k) : (Fin k × V) ⊕ W → Line V W k
  | .inl (i,v)=>atCell k i v | .inr w=>atTail k w

theorem emit_read {V W} (k) (v : Line V W k) : emitLine k (readLine k v)=v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases v with u|rest
    · rfl
    · have eq := ih rest
      cases e : readLine k rest with
      | inl p => obtain ⟨i,v⟩ := p; rw [e] at eq; simp only [readLine,e,emitLine,atCell,Fin.cases_succ]; exact congrArg (Sum.inr (α:=V)) eq
      | inr w => rw [e] at eq; simp only [readLine,e,emitLine,atTail]; exact congrArg (Sum.inr (α:=V)) eq

def choosePair (s : Bool) (d : Fin 2) : Base.Pair := if s then .inl d else .inr d

def RailVertex.emit {F : Formula n} : RailVertex F → Base.Vertex F.length (relayNames F).length n
  | .clause i v=>atCell _ i v
  | .relay j o v=>atTail _ (atCell _ (relayId F j o) v)
  | .variable x s v=>atTail _ (atTail _ (atCell _ x (choosePair s v)))
  | .spare s v=>atTail _ (atTail _ (atTail _ (choosePair s v)))

def readRail (F : Formula n) (v : Base.Vertex F.length (relayNames F).length n) : RailVertex F :=
  match readLine F.length v with
  | .inl (i,d)=>.clause i d
  | .inr w=>match readLine (relayNames F).length w with
    | .inl (i,d)=>let (j,o) := (relayNames F).get i; .relay j o d
    | .inr v=>match readLine n v with
      | .inl (x,.inl d)=>.variable x true d | .inl (x,.inr d)=>.variable x false d
      | .inr (.inl d)=>.spare true d | .inr (.inr d)=>.spare false d

theorem read_emit_rail {F : Formula n} (t : RailVertex F) : readRail F t.emit=t := by
  cases t with
  | clause i v => simp [RailVertex.emit,readRail,read_cell]
  | relay j o v => simp [RailVertex.emit,readRail,read_cell,read_tail,List.get_eq_getElem,relay_lookup]
  | «variable» x s d => cases s <;> simp [RailVertex.emit,readRail,read_cell,read_tail,choosePair]
  | spare s d => cases s <;> simp [RailVertex.emit,readRail,read_tail,choosePair]

theorem relay_id_get (F : Formula n) (i : Fin (relayNames F).length) :
    relayId F ((relayNames F).get i).1 ((relayNames F).get i).2=i := by
  let j := relayId F ((relayNames F).get i).1 ((relayNames F).get i).2
  have hit : (relayNames F).get j=(relayNames F).get i := relay_lookup F _ _
  change j=i
  apply Fin.ext
  by_cases same:j.val=i.val
  · exact same
  · have split : j.val<i.val ∨ i.val<j.val := by omega
    rcases split with lt|lt
    · exact False.elim (List.pairwise_iff_getElem.mp (relay_names_unique F) _ _ j.isLt i.isLt lt hit)
    · exact False.elim (List.pairwise_iff_getElem.mp (relay_names_unique F) _ _ i.isLt j.isLt lt hit.symm)

theorem emit_read_rail (F : Formula n) (v : Base.Vertex F.length (relayNames F).length n) :
    (readRail F v).emit=v := by
  have main := emit_read F.length v
  cases h : readLine F.length v with
  | inl p => rcases p with ⟨i,d⟩;rw [h] at main;exact (by simpa [readRail,h,RailVertex.emit,emitLine] using main)
  | inr w =>
    rw [h] at main
    apply Eq.trans _ main
    have mid := emit_read (relayNames F).length w
    cases r : readLine (relayNames F).length w with
    | inl p =>
      rcases p with ⟨i,d⟩
      rw [r] at mid
      simp only [readRail,h,r,RailVertex.emit,relay_id_get,emitLine]
      exact congrArg (atTail F.length) mid
    | inr z =>
      rw [r] at mid
      have tail := emit_read n z
      cases t : readLine n z with
      | inl p =>
        rcases p with ⟨x,d|d⟩ <;> rw [t] at tail <;>
          simp only [readRail,h,r,t,RailVertex.emit,choosePair,Bool.true_eq,Bool.false_eq_true,if_true,if_false,emitLine] <;>
          exact congrArg (atTail F.length) ((congrArg (atTail (relayNames F).length) tail).trans mid)
      | inr p =>
        cases p <;> rw [t] at tail <;>
          simp only [readRail,h,r,t,RailVertex.emit,choosePair,Bool.true_eq,Bool.false_eq_true,if_true,if_false,emitLine] <;>
          exact congrArg (atTail F.length) ((congrArg (atTail (relayNames F).length) tail).trans mid)

end DiceReduction.Plesnik.Layout
