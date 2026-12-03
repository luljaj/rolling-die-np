import DiceReduction.SwitchBoardRoute

namespace DiceReduction

/-- Individual physical strands on the board, before the choice of the
    direction in which the global route traverses each strand. -/
structure ValidStrand (b : Board) (vs : List Visit) : Prop where
  nonempty : vs ≠ []
  labels : ∀ v ∈ vs, (DiceSwitch.pose v.orientation).top = b.label v.square
  moves : Consecutive LegalMove vs

def Joins {α : Type} (rel : α → α → Prop) (xs ys : List α) : Prop :=
  ∀ a b, xs.getLast? = some a → ys.head? = some b → rel a b

theorem Consecutive.append_of_join {α : Type} {rel : α → α → Prop} {xs ys : List α}
    (left : Consecutive rel xs) (right : Consecutive rel ys) (joinEnds : Joins rel xs ys) :
    Consecutive rel (xs++ys) := by
  match xs,ys with
  | [], _ => exact right
  | [_], [] => exact left
  | [a], b::more => exact ⟨joinEnds a b rfl rfl,right⟩
  | a::b::more, _ =>
    exact ⟨left.1,Consecutive.append_of_join left.2 right joinEnds⟩

theorem Consecutive.reverse_symm {α : Type} {rel : α → α → Prop}
    (sym : ∀ {a b}, rel a b → rel b a) {xs : List α} (moves : Consecutive rel xs) :
    Consecutive rel xs.reverse := by
  match xs with
  | [] | [_] => trivial
  | a :: b :: tail =>
    rw [List.reverse_cons]
    apply Consecutive.append_of_join (Consecutive.reverse_symm sym moves.2) (by trivial)
    intro v w hv hw
    simp only [List.getLast?_reverse,List.head?_cons,Option.some.injEq] at hv hw
    subst v w
    exact sym moves.1

def orient (s : List Visit × Bool) : List Visit := if s.2 then s.1.reverse else s.1

theorem ValidStrand.oriented {b : Board} {s : List Visit} (h : ValidStrand b s) (flip : Bool) :
    ValidStrand b (orient (s,flip)) := by
  cases flip with
  | false => exact h
  | true =>
    change ValidStrand b s.reverse
    exact ⟨fun eq => h.nonempty (List.reverse_eq_nil_iff.mp eq),
      fun v hv => h.labels v (List.mem_reverse.mp hv),h.moves.reverse_symm legal_move_symm⟩

theorem ValidStrand.flatten_moves {b : Board} {pieces : List (List Visit)}
    (localValid : ∀ p ∈ pieces, ValidStrand b p)
    (joins : Consecutive (Joins LegalMove) pieces) : Consecutive LegalMove pieces.flatten := by
  match pieces with
  | [] => trivial
  | [p] => simpa using (localValid p (by simp)).moves
  | p :: q :: more =>
    have hp := localValid p List.mem_cons_self
    have hq := localValid q (by simp)
    have tailValid := ValidStrand.flatten_moves (fun t ht => localValid t (List.mem_cons_of_mem _ ht)) joins.2
    apply Consecutive.append_of_join hp.moves tailValid
    intro a b ha hb
    apply joins.1 a b ha
    cases q with
    | nil => exact (hq.nonempty rfl).elim
    | cons first tail => exact hb

private theorem oriented_partition (xs : List (List Visit × Bool)) :
    (xs.map orient).flatten.Perm (xs.map Prod.fst).flatten := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons head tail ih =>
    rcases head with ⟨p,flip⟩
    change (orient (p,flip) ++ _).Perm (p ++ _)
    apply List.Perm.append _ ih
    cases flip
    · exact List.Perm.refl _
    · exact List.reverse_perm _

/-- Glue a single ordered traversal of every strand. The caller only checks
    endpoints after reordering and reversing strands. All internal rolls and
    the final whole-board permutation are inherited from the pieces. -/
theorem glue_strands {b : Board} (pieces : List (List Visit)) (walk : List (List Visit × Bool))
    (valid : ∀ p ∈ pieces, ValidStrand b p)
    (partition : (pieces.flatten.map Visit.square).Perm b.squares)
    (usesAll : (walk.map Prod.fst).Perm pieces)
    (connections : Consecutive (Joins LegalMove) (walk.map orient)) :
    Route b (walk.map orient).flatten := by
  have allValid (p) (hp : p∈walk.map orient) : ValidStrand b p := by
    obtain ⟨⟨original,dir⟩,mem,rfl⟩ := List.mem_map.mp hp
    exact (valid original (usesAll.mem_iff.mp (List.mem_map.mpr ⟨_,mem,rfl⟩))).oriented dir
  refine ⟨((oriented_partition walk).trans usesAll.flatten |>.map Visit.square).trans partition,?_,
    ValidStrand.flatten_moves allValid connections⟩
  intro v hv
  obtain ⟨p,hp,inPiece⟩ := List.mem_flatten.mp hv
  exact (allValid p hp).labels v inPiece

end DiceReduction
