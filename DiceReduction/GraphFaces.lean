import DiceReduction.GraphPinMap

namespace DiceReduction.Graph
open Plane

/-- Trace a cyclic sequence of labelled sides. Both labels may coincide
on a bridge. -/
inductive SideWalk {A B : Type} (front back : A→B) : B → List A → B → Prop where
  | empty (v) : SideWalk front back v [] v
  | step (a) : SideWalk front back (back a) xs t → SideWalk front back (front a) (a::xs) t

def SideCycle {A B : Type} (front back : A→B) (xs : List A) :=
  ∃ t, SideWalk front back t xs t

theorem SideWalk.at_nil {A B f g s t} (w : @SideWalk A B f g s [] t) : s=t := by cases w; rfl

theorem SideWalk.at_start {A B f g x xs s t} (w : @SideWalk A B f g s (x::xs) t) :
    f x = s := by cases w; rfl

@[simp] theorem side_walk_nil {A B f g s t} : @SideWalk A B f g s [] t ↔ s=t :=
  ⟨SideWalk.at_nil,fun e => e ▸ .empty _⟩

@[simp] theorem side_walk_cons {A B f g s t x xs} :
    @SideWalk A B f g s (x::xs) t ↔ f x = s ∧ SideWalk f g (g x) xs t := by
  constructor
  · intro w; cases w with | step _ tail => exact ⟨rfl,tail⟩
  · rintro ⟨rfl,w⟩; exact .step _ w

@[simp] theorem side_cycle_cons {A B f g x xs} :
    @SideCycle A B f g (x::xs) ↔ SideWalk f g (g x) xs (f x) := by
  constructor
  · rintro ⟨_,w⟩
    obtain ⟨rfl,tail⟩ := side_walk_cons.mp w
    exact tail
  · intro w; exact ⟨_,.step _ w⟩

theorem SideWalk.adjacent {A B f g xs s t} (w : @SideWalk A B f g s xs t)
    (i) (h : i+1 < xs.length) :
    g xs[i] = f xs[i+1] := by
  induction w generalizing i with
  | empty => simp at h
  | @step rest t a walk ih =>
    cases i with
    | zero =>
      cases rest with
      | nil => simp at h
      | cons b more => exact walk.at_start.symm
    | succ i => exact ih i (by simpa using h)

theorem SideWalk.at_end {A B f g xs s t} (w : @SideWalk A B f g s xs t)
    (i) (h : i+1 = xs.length) : g xs[i] = t := by
  induction w generalizing i with
  | empty => simp at h
  | @step rest t a walk ih =>
    cases i with
    | zero =>
      cases rest with
      | nil => exact walk.at_nil
      | cons => simp at h
    | succ i => exact ih i (by simpa using h)

theorem SideCycle.atIndex {A B f g xs} (cyc : @SideCycle A B f g xs) (i) (hi : i<xs.length) :
    g xs[i] = f (xs[(i+1) % xs.length]'(Nat.mod_lt _ (by omega))) := by
  obtain ⟨t,w⟩ := cyc
  by_cases more : i+1<xs.length
  · simpa [Nat.mod_eq_of_lt more] using w.adjacent i more
  · have last : i+1=xs.length := by omega
    have finish := w.at_end i last
    rw [last]
    cases xs with
    | nil => simp at hi
    | cons a rest => simpa using finish.trans w.at_start.symm

/-- The ordinary complementary faces of the contact incidence graph
survive on its even darts. Each disk contributes one additional odd
face when its incident wires are traced around its boundary. -/
def pinFace {n O B} (front : @Contact n O→B) : Pin O→Sum B (Vertex n)
  | .even c => .inl (front c)
  | .odd c => .inr (disk c)

theorem face_previous {n O B} (L : @DiskLists n O) (front back : Contact O → B)
    (shells : ∀ v, SideCycle back front (L.ring v)) (c : Contact O) :
    front (prevContact L.order c) = back c := by
  let p := prevContact L.order c
  have present := (L.belongs (disk p) p).mpr rfl
  obtain ⟨i,hi,ident⟩ := List.getElem_of_mem present
  have nextAt := L.next_at (disk p) i hi
  have labels := (shells (disk p)).atIndex i hi
  rw [ident] at labels nextAt
  rw [← nextAt] at labels
  exact labels.trans (congrArg back (next_previous L.order c))

theorem sideWalk_dual {n O B} (r : @DiskOrder n O) (front back : Contact O→B)
    (matchSide : ∀ c, front (prevContact r c) = back c)
    {s t xs} (walk : SideWalk front back s xs t) :
    DualWalk (exterior r) (pinFace front) (.inl s) (xs.flatMap interval) (.inl t) := by
  induction walk with
  | empty => exact .empty _
  | step c _ ih =>
    apply DualWalk.step (m:=exterior r) (face:=pinFace front) (.even c)
    have odd := DualWalk.step (m:=exterior r) (face:=pinFace front) (.odd c)
      (show DualWalk _ _ (pinFace front (exterior r (.odd c))) _ _ from
        (show Sum.inl (front (prevContact r c)) = (Sum.inl (back c) : Sum B (Vertex n)) from
          congrArg Sum.inl (matchSide c)) ▸ ih)
    simpa only [exterior,pinFace,r.home,List.flatMap_cons,interval,List.cons_append,List.nil_append] using odd

/-- Sides of the source selectors, in their physical ring order. -/
def tailRing {n O} (small : @Small n O) (i : Fin n) : List (Contact O) :=
  let a := Contact.finger i (first small i)
  let b := Contact.finger i (second small i)
  if O.arity i=2 then [b false,b true,.root i,a false,a true] else [.root i,a false,a true]

theorem tail_pins {n O} (small : @Small n O) (i : Fin n) :
    (tailBox small i).pins = (tailRing small i).flatMap interval := by
  by_cases two : O.arity i=2 <;> simp [tailBox,tailRing,two]

theorem disk_face_cycles {n O B} (small : @Small n O) (L : DiskLists O)
    (front back : Contact O→B)
    (shells : ∀ v, SideCycle back front (L.ring v))
    (marks : ∀ v, front (.mark v) = back (.mark v))
    (tails : ∀ i, SideCycle front back (tailRing small i))
    {d} (hd : d ∈ boxes small) : DualCycle (exterior L.order) (pinFace front) d.pins := by
  have lift {xs} (cw : SideCycle front back xs) : DualCycle (exterior L.order) (pinFace front)
      (xs.flatMap interval) := by
    obtain ⟨t,w⟩ := cw
    exact ⟨_,sideWalk_dual L.order front back (face_previous L front back shells) w⟩
  rcases List.mem_append.mp hd with mark|tail
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp mark
    apply lift (xs := [.mark v])
    exact ⟨_,.step _ ((marks v) ▸ SideWalk.empty _)⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp tail
    rw [tail_pins]; exact lift (tails i)

end DiceReduction.Graph