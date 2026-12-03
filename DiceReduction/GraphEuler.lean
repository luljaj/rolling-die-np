import DiceReduction.GraphSourceFaces

namespace DiceReduction.Graph
open Plane

def tailArrows {n O} (small : @Small n O) (i : Fin n) : List (Arrow O) :=
  if O.arity i=2 then [startArc small i,endArc small i] else [startArc small i]

def headArrows {n O} (F : @Fan n O) (j : Fin n) : List (Arrow O) :=
  F.near j :: (F.far j).toList

def arrows {n O} (small : @Small n O) := (List.finRange n).flatMap (tailArrows small)
def doubles {n O} (F : @Fan n O) := (List.finRange n).filter (fun j => (F.far j).isSome)

theorem fin_present {n} (i : Fin n) : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩

theorem tail_listed {n O} (small : @Small n O) (i : Fin n) (e : Arrow O) :
    e ∈ tailArrows small i ↔ e.tail = i := by
  obtain ⟨k,w⟩ := e
  by_cases two : O.arity i=2
  · simp only [tailArrows,if_pos two,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (eqv|eqv) <;> exact congrArg Arrow.tail eqv
    · intro eqv; change k=i at eqv; subst i
      rcases binary_cases small k two w with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · simp only [tailArrows,if_neg two,List.mem_singleton]
    constructor
    · apply congrArg Arrow.tail
    · intro eqv; change k=i at eqv; subst i
      rw [unary_only small k two w]; rfl

theorem head_listed {n O} (F : @Fan n O) (j : Fin n) (e : Arrow O) :
    e ∈ headArrows F j ↔ e.target=j := by
  simp only [headArrows,List.mem_cons,Option.mem_toList]
  constructor
  · rintro (rfl|hit)
    · exact F.nearTarget _
    · exact F.farTarget _ _ hit
  · rintro rfl; exact F.all e

private theorem bundle_unique {A C} {boxes : List C} {items : C→List A} {owner : A→C}
    (unique : boxes.Nodup) (localUnique : ∀ c, (items c).Nodup)
    (home : ∀ c x, x∈items c ↔ owner x=c) : (boxes.flatMap items).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun c _ => localUnique c,unique.imp ?_⟩
  intro c d diff x hx y hy e
  exact diff (((home _ _).mp hx).symm.trans (e ▸ (home _ _).mp hy))

private theorem outgoing_unique {n O} (small : @Small n O) : (arrows small).Nodup := by
  apply bundle_unique (owner:=Arrow.tail) (fin_unique n) _ (tail_listed small)
  intro i
  by_cases two : O.arity i=2
  · have ne : startArc small i ≠ endArc small i := by
      intro e
      have eqv := congrArg (fun a : Arrow O => a.choice.val) e
      simp [startArc,endArc,first,second,two] at eqv
    simp [tailArrows,two,ne,List.nodup_cons]
  · simp [tailArrows,two]

private theorem incoming_unique {n O} (F : @Fan n O) :
    ((List.finRange n).flatMap (headArrows F)).Nodup := by
  apply bundle_unique (owner:=Arrow.target) (fin_unique n) _ (head_listed F)
  intro j
  cases far : F.far j with
  | none => simp [headArrows,far]
  | some e =>
    have ne : F.near j ≠ e := fun eqv => F.different j (eqv ▸ far)
    simp [headArrows,far,List.nodup_cons,ne]

theorem arrow_count {n O} (small : @Small n O) (F : Fan O) :
    (arrows small).length = n + (doubles F).length := by
  have out (e : Arrow O) : e ∈ arrows small :=
    List.mem_flatMap.mpr ⟨_,fin_present _,(tail_listed _ _ _).mpr rfl⟩
  have inc (e : Arrow O) : e ∈ (List.finRange n).flatMap (headArrows F) :=
    List.mem_flatMap.mpr ⟨_,fin_present _,(head_listed _ _ _).mpr rfl⟩
  have same := Nat.le_antisymm (finite_bound (outgoing_unique small) (fun e _ => inc e))
    (finite_bound (incoming_unique F) (fun e _ => out e))
  have tally (js : List (Fin n)) : (js.flatMap (headArrows F)).length =
      js.length + (js.filter (fun j => (F.far j).isSome)).length := by
    induction js with
    | nil => rfl
    | cons j js ih => cases h : F.far j <;> simp [headArrows,h,ih] <;> omega
  simp [same,tally,doubles]

theorem box_pin_count {n O} (small : @Small n O) :
    ((boxes small).flatMap Disk.pins).length = 2*(3*n+1)+4*(arrows small).length := by
  have marks (vs : List (Vertex n)) :
      ((vs.map (markBox (O:=O))).flatMap Disk.pins).length = 2*vs.length := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [List.flatMap_cons,markBox,interval,ih]; omega
  have tails (is : List (Fin n)) :
      ((is.map (tailBox small)).flatMap Disk.pins).length =
        2*is.length + 4*(is.flatMap (tailArrows small)).length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      cases h : decide (O.arity i=2) with
      | true =>
        have two := of_decide_eq_true h
        simp [tailBox,two,tailArrows,interval,ih]; omega
      | false =>
        have one := of_decide_eq_false h
        simp [tailBox,one,tailArrows,interval,ih]; omega
  unfold boxes arrows
  rw [List.flatMap_append,List.length_append,marks,tails]
  simp [vertices]; omega

end DiceReduction.Graph