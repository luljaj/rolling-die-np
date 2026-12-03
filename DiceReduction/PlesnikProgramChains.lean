import DiceReduction.PlesnikTemplateMap

namespace DiceReduction.Plesnik.PortGraphs
open SlotGraph

def mappedSlot (f : V → W) (op : Patch V) (i : Fin (slotCount op + 1)) : Tag W :=
  let t := patchSlots op i
  (f t.1, t.2)

theorem mappedSlot_comp (f : V → W) (h : W → Z) (op : Patch V) (i : Fin (slotCount op + 1)) :
    mappedSlot (h ∘ f) op i = (h (mappedSlot f op i).1, (mappedSlot f op i).2) := rfl

private theorem mappedSlot_single (f : V → W) (a : Coupling V) (i : Fin 2) :
    mappedSlot f (.single a) i = patchSlots ((Patch.single a).map f) i := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 | 1 => rfl
  | _ + 2 => omega

private theorem mappedSlot_crossing (f : V → W) (a b : Coupling V) (i : Fin 4) :
    mappedSlot f (.crossing a b) i = patchSlots ((Patch.crossing a b).map f) i := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | _ + 4 => omega

theorem separated_map_comp (f : V → W) (h : W → Z) (inj : ∀ {x y}, h x = h y → x = y)
    (op : Patch V) (sep : Separated (op.map f)) : Separated (op.map (h ∘ f)) := by
  cases op with
  | single a =>
    intro i j eqv
    apply sep i j
    rw [← mappedSlot_single f a i, ← mappedSlot_single f a j]
    rw [← mappedSlot_single (h ∘ f) a i, ← mappedSlot_single (h ∘ f) a j] at eqv
    exact Prod.ext (inj (congrArg Prod.fst eqv)) (congrArg (Prod.snd : Tag Z → Bool) eqv)
  | crossing a b =>
    intro i j eqv
    apply sep i j
    rw [← mappedSlot_crossing f a b i, ← mappedSlot_crossing f a b j]
    rw [← mappedSlot_crossing (h ∘ f) a b i, ← mappedSlot_crossing (h ∘ f) a b j] at eqv
    exact Prod.ext (inj (congrArg Prod.fst eqv)) (congrArg (Prod.snd : Tag Z → Bool) eqv)

theorem separated_map (f : V → W) (inj : ∀ {x y}, f x = f y → x = y)
    (op : Patch V) (sep : Separated op) : Separated (op.map f) := by
  have idMap : Separated (op.map id) := by
    cases op with
    | single a =>
      intro i j eqv
      apply sep i j
      rw [← mappedSlot_single id a i, ← mappedSlot_single id a j] at eqv
      exact eqv
    | crossing a b =>
      intro i j eqv
      apply sep i j
      rw [← mappedSlot_crossing id a b i, ← mappedSlot_crossing id a b j] at eqv
      exact eqv
  exact separated_map_comp id f inj op idMap

private theorem wire_enabled [DecidableEq V] (g : SlotGraph V) (n : Nat) (c : Fin n → Coupling V)
    (v : V) (b : Bool) :
    (wireAll g n c).enabled (oldVertex n v) b = g.enabled v b := by
  match n with
  | 0 => rfl
  | k + 1 => exact wire_enabled (g.xor (c 0).1 (c 0).2) k (fun i => liftPair (c i.succ)) (.inl v) b

theorem install_enabled [DecidableEq V] (g : SlotGraph V) (op : Patch V) (v : V) (b : Bool) :
    (install g op).graph.enabled ((install g op).original v) b = g.enabled v b := by
  cases op with
  | single _ => rfl
  | crossing c d => exact wire_enabled (crossCore g c) 5 (mini d) _ b

theorem program_enabled [DecidableEq W] (g : SlotGraph W) (loc : V → W) (ops : List (Patch V))
    (t : Tag W) :
    (patchProgram g loc ops).graph.enabled ((patchProgram g loc ops).original t.1) t.2 =
      g.enabled t.1 t.2 := by
  match ops with
  | [] => rfl
  | op :: rest =>
    let a := install g (op.map loc)
    letI := a.decEq
    exact (program_enabled a.graph (a.original ∘ loc) rest (a.original t.1, t.2)).trans
      (install_enabled g (op.map loc) t.1 t.2)

theorem install_mapped_unchanged [DecidableEq W] (g : SlotGraph W) (loc : V → W) (op : Patch V)
    (t : Tag W) (away : ∀ i, t ≠ mappedSlot loc op i) :
    (install g (op.map loc)).graph.dest ((install g (op.map loc)).original t.1) t.2 =
      (install g (op.map loc)).original (g.dest t.1 t.2) := by
  cases op with
  | single c =>
    exact install_unchanged g ((Patch.single c).map loc) t (fun i => by
      rw [← mappedSlot_single loc c i]; exact away i)
  | crossing c d =>
    exact install_unchanged g ((Patch.crossing c d).map loc) t (fun i => by
      rw [← mappedSlot_crossing loc c d i]; exact away i)

theorem program_unchanged [DecidableEq W] (g : SlotGraph W) (loc : V → W) (ops : List (Patch V))
    (t : Tag W) (away : ∀ op ∈ ops, ∀ i, t ≠ mappedSlot loc op i) :
    (patchProgram g loc ops).graph.dest ((patchProgram g loc ops).original t.1) t.2 =
      (patchProgram g loc ops).original (g.dest t.1 t.2) := by
  match ops with
  | [] => rfl
  | op :: rest =>
    let a := install g (op.map loc)
    letI := a.decEq
    have step := install_mapped_unchanged g loc op t (away op (List.mem_cons_self ..))
    have restAway : ∀ op' ∈ rest, ∀ i,
        (a.original t.1, t.2) ≠ mappedSlot (a.original ∘ loc) op' i := by
      intro op' h' i eqv
      apply away op' (List.mem_cons_of_mem _ h') i
      exact Prod.ext (a.injective (congrArg Prod.fst eqv)) (congrArg (Prod.snd : Tag a.Vertex → Bool) eqv)
    have ih := program_unchanged a.graph (a.original ∘ loc) rest (a.original t.1, t.2) restAway
    exact ih.trans (congrArg (patchProgram a.graph (a.original ∘ loc) rest).original step)

/-! ### Lifting any `PortMap` across `patchProgram` -/

def liftPortMap [DecidableEq W] (g : SlotGraph W) (loc : V → W) (ops : List (Patch V))
    (M : PortMap X W) : PortMap X (patchProgram g loc ops).Vertex where
  point x := (patchProgram g loc ops).original (M.point x)
  bit := M.bit
  valid p := M.valid p ∧ ∀ op ∈ ops, ∀ i, M.tag p ≠ mappedSlot loc op i
  trusted := M.trusted
  inject := by
    intro p q hp hq eqv
    apply M.inject p q hp.1 hq.1
    exact Prod.ext ((patchProgram g loc ops).injective (congrArg Prod.fst eqv))
      (congrArg (Prod.snd : Tag (patchProgram g loc ops).Vertex → Bool) eqv)

theorem liftPortMap_agrees [DecidableEq W] (g : SlotGraph W) (loc : V → W) (ops : List (Patch V))
    {X : Type} {h : SlotGraph X} (M : PortMap X W) (ok : M.Agrees h g) :
    (liftPortMap g loc ops M).Agrees h (patchProgram g loc ops).graph := by
  constructor
  · intro p ⟨hv, untouched⟩
    exact (program_unchanged g loc ops (M.tag p) untouched).trans
      (congrArg (patchProgram g loc ops).original (ok.dest p hv))
  · intro p ht
    exact (program_enabled g loc ops (M.tag p)).trans (ok.enabled p ht)

/-! ### Template anatomy and `mappedBasedMap` -/

abbrev templateExpansion (op : Patch V) : Expansion (TemplateBase op) :=
  install (stubs (slotCount op)) (templateOp op)

def srcStub {op : Patch V} (i : Fin (slotCount op + 1)) : TemplateBase op :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

def dstStub {op : Patch V} (i : Fin (slotCount op + 1)) : TemplateBase op :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

def IsInternal (op : Patch V) (x : (templateExpansion op).Vertex) : Prop :=
  ∀ k : TemplateBase op, x ≠ (templateExpansion op).original k

def entryVertex (op : Patch V) (i : Fin (slotCount op + 1)) : (templateExpansion op).Vertex :=
  (templateExpansion op).graph.dest ((templateExpansion op).original (srcStub i)) false

def exitSlot : (op : Patch V) → Fin (slotCount op + 1) → Tag (templateExpansion op).Vertex
  | .single _, i =>
    match i.val with
    | 0 => (.inr 3, true)
    | _ => (.inr 4, true)
  | .crossing _ _, i =>
    match i.val with
    | 0 => (oldVertex 5 (.inl (.inr 3)), true)
    | 1 => (.inr 4, true)
    | 2 => (oldVertex 5 (.inl (.inr 4)), true)
    | _ => (oldVertex 4 (.inr 3), true)

theorem exitSlot_bit (op : Patch V) (i : Fin (slotCount op + 1)) : (exitSlot op i).2 = true := by
  cases op with
  | single _ =>
    rcases i with ⟨i, hi⟩
    change i < 2 at hi
    match i with | 0 | 1 => rfl | _ + 2 => omega
  | crossing _ _ =>
    rcases i with ⟨i, hi⟩
    change i < 4 at hi
    match i with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega

private theorem oldVertex_inj (n : Nat) {u v : X} (h : oldVertex n u = oldVertex n v) : u = v := by
  match n with
  | 0 => exact h
  | k + 1 => exact Sum.inl.inj (oldVertex_inj k h)

theorem entryVertex_internal (op : Patch V) (i : Fin (slotCount op + 1)) :
    IsInternal op (entryVertex op i) := by
  cases op with
  | single _ =>
    rcases i with ⟨i, hi⟩
    change i < 2 at hi
    match i with
    | 0 => intro k eqv; cases eqv
    | 1 => intro k eqv; cases eqv
    | _ + 2 => omega
  | crossing _ _ =>
    rcases i with ⟨i, hi⟩
    change i < 4 at hi
    match i with
    | 0 =>
      intro k eqv
      have e : (Sum.inl (.inr 0) : Core (Fin 8)) = .inl (.inl k) := oldVertex_inj 5 eqv
      cases e
    | 1 =>
      intro k eqv
      have e : (Sum.inr 7 : expanded 4 (Core (Fin 8)) ⊕ Fin 8) = .inl _ := eqv
      cases e
    | 2 =>
      intro k eqv
      have e : (Sum.inl (.inr 7) : Core (Fin 8)) = .inl (.inl k) := oldVertex_inj 5 eqv
      cases e
    | 3 =>
      intro k eqv
      have e : (Sum.inr 0 : Core (Fin 8) ⊕ Fin 8) = .inl (.inl (.inl k)) := oldVertex_inj 4 eqv
      cases e
    | _ + 4 => omega

theorem exitSlot_internal (op : Patch V) (i : Fin (slotCount op + 1)) :
    IsInternal op (exitSlot op i).1 := by
  cases op with
  | single _ =>
    rcases i with ⟨i, hi⟩
    change i < 2 at hi
    match i with
    | 0 => intro k eqv; cases eqv
    | 1 => intro k eqv; cases eqv
    | _ + 2 => omega
  | crossing _ _ =>
    rcases i with ⟨i, hi⟩
    change i < 4 at hi
    match i with
    | 0 =>
      intro k eqv
      have e : (Sum.inl (.inr 3) : Core (Fin 8)) = .inl (.inl k) := oldVertex_inj 5 eqv
      cases e
    | 1 =>
      intro k eqv
      have e : (Sum.inr 4 : expanded 4 (Core (Fin 8)) ⊕ Fin 8) = .inl _ := eqv
      cases e
    | 2 =>
      intro k eqv
      have e : (Sum.inl (.inr 4) : Core (Fin 8)) = .inl (.inl k) := oldVertex_inj 5 eqv
      cases e
    | 3 =>
      intro k eqv
      have e : (Sum.inr 3 : Core (Fin 8) ⊕ Fin 8) = .inl (.inl (.inl k)) := oldVertex_inj 4 eqv
      cases e
    | _ + 4 => omega

theorem exitSlot_dest (op : Patch V) (i : Fin (slotCount op + 1)) :
    (templateExpansion op).graph.dest (exitSlot op i).1 (exitSlot op i).2 =
      (templateExpansion op).original (dstStub i) := by
  cases op with
  | single _ =>
    rcases i with ⟨i, hi⟩
    change i < 2 at hi
    match i with | 0 | 1 => rfl | _ + 2 => omega
  | crossing _ _ =>
    rcases i with ⟨i, hi⟩
    change i < 4 at hi
    match i with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega

theorem exitSlot_enabled (op : Patch V) (i : Fin (slotCount op + 1)) :
    (templateExpansion op).graph.enabled (exitSlot op i).1 (exitSlot op i).2 = true := by
  cases op with
  | single _ =>
    rcases i with ⟨i, hi⟩
    change i < 2 at hi
    match i with | 0 | 1 => rfl | _ + 2 => omega
  | crossing _ _ =>
    rcases i with ⟨i, hi⟩
    change i < 4 at hi
    match i with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega

def mappedBasedMap [DecidableEq W] (g : SlotGraph W) (f : V → W) (op : Patch V)
    (distinct : Separated (op.map f)) :
    PortMap (templateExpansion op).Vertex (install g (op.map f)).Vertex :=
  match op with
  | .single a => basedMap g ((Patch.single a).map f) distinct
  | .crossing a b => basedMap g ((Patch.crossing a b).map f) distinct

theorem mappedBasedMap_agrees [DecidableEq W] (g : SlotGraph W) (f : V → W) (op : Patch V)
    (distinct : Separated (op.map f)) :
    (mappedBasedMap g f op distinct).Agrees
      (templateExpansion op).graph (install g (op.map f)).graph := by
  cases op with
  | single a => exact template_correct g ((Patch.single a).map f) distinct
  | crossing a b => exact template_correct g ((Patch.crossing a b).map f) distinct

/-! ### `iterMap` and `mappedBasedMap` behavior on boundary vs. internal vertices -/

private theorem iterMap_old_point (M : PortMap X Y) (k : Nat) (x : X) :
    (iterMap M k).point (oldVertex k x) = oldVertex k (M.point x) := by
  match k with
  | 0 => rfl
  | k + 1 => exact iterMap_old_point (extendMap M (Fin 8)) k (.inl x)

private theorem iterMap_old_bit (M : PortMap X Y) (k : Nat) (x : X) (s : Bool) :
    (iterMap M k).bit (oldVertex k x) s = M.bit x s := by
  match k with
  | 0 => rfl
  | k + 1 => exact iterMap_old_bit (extendMap M (Fin 8)) k (.inl x) s

private theorem iterMap_old_valid (M : PortMap X Y) (k : Nat) (x : X) (s : Bool) :
    (iterMap M k).valid (oldVertex k x, s) ↔ M.valid (x, s) := by
  match k with
  | 0 => exact Iff.rfl
  | k + 1 => exact iterMap_old_valid (extendMap M (Fin 8)) k (.inl x) s

private theorem iterMap_old_trusted (M : PortMap X Y) (k : Nat) (x : X) (s : Bool) :
    (iterMap M k).trusted (oldVertex k x, s) ↔ M.trusted (x, s) := by
  match k with
  | 0 => exact Iff.rfl
  | k + 1 => exact iterMap_old_trusted (extendMap M (Fin 8)) k (.inl x) s

private theorem iterMap_exhaust (M : PortMap X Y) (k : Nat) (w : expanded k Y) :
    (∃ y : Y, w = oldVertex k y) ∨
    (∃ z : expanded k X, (∀ x : X, z ≠ oldVertex k x) ∧ w = (iterMap M k).point z) := by
  match k with
  | 0 => exact Or.inl ⟨w, rfl⟩
  | k + 1 =>
    rcases iterMap_exhaust (extendMap M (Fin 8)) k w with ⟨v, rfl⟩ | ⟨z, hz, rfl⟩
    · cases v with
      | inl y => exact Or.inl ⟨y, rfl⟩
      | inr i =>
        refine Or.inr ⟨oldVertex k (.inr i), ?_, ?_⟩
        · intro x eqv
          have e : (Sum.inr i : X ⊕ Fin 8) = .inl x := oldVertex_inj k eqv
          cases e
        · exact (iterMap_old_point (extendMap M (Fin 8)) k (.inr i)).symm
    · exact Or.inr ⟨z, fun x eqv => hz (.inl x) eqv, rfl⟩

private theorem oldVertex_or_not (k : Nat) (z : expanded k X) :
    (∃ x : X, z = oldVertex k x) ∨ (∀ x : X, z ≠ oldVertex k x) := by
  match k with
  | 0 => exact Or.inl ⟨z, rfl⟩
  | k + 1 =>
    rcases oldVertex_or_not k z with ⟨u, rfl⟩ | h
    · cases u with
      | inl x => exact Or.inl ⟨x, rfl⟩
      | inr i =>
        refine Or.inr (fun x eqv => ?_)
        have e : (Sum.inr i : X ⊕ Fin 8) = .inl x := oldVertex_inj k eqv
        cases e
    · exact Or.inr (fun x eqv => h (.inl x) eqv)

private theorem iterMap_nonold (M : PortMap X Y) (k : Nat) (z : expanded k X)
    (nonold : ∀ x : X, z ≠ oldVertex k x) (s : Bool) :
    (iterMap M k).valid (z, s) ∧
    (iterMap M k).trusted (z, s) ∧
    (iterMap M k).bit z s = s ∧
    (∀ y : Y, (iterMap M k).point z ≠ oldVertex k y) := by
  match k with
  | 0 => exact False.elim (nonold z rfl)
  | k + 1 =>
    rcases oldVertex_or_not k z with ⟨u, rfl⟩ | h
    · cases u with
      | inl x => exact False.elim (nonold x rfl)
      | inr i =>
        refine ⟨(iterMap_old_valid (extendMap M (Fin 8)) k (.inr i) s).mpr trivial,
          (iterMap_old_trusted (extendMap M (Fin 8)) k (.inr i) s).mpr trivial,
          iterMap_old_bit (extendMap M (Fin 8)) k (.inr i) s, ?_⟩
        intro y eqv
        change (iterMap (extendMap M (Fin 8)) k).point (oldVertex k (.inr i)) = oldVertex k (.inl y) at eqv
        rw [iterMap_old_point (extendMap M (Fin 8)) k (.inr i)] at eqv
        have e : (Sum.inr i : Y ⊕ Fin 8) = .inl y := oldVertex_inj k eqv
        cases e
    · obtain ⟨hv, ht, hb, hne⟩ := iterMap_nonold (extendMap M (Fin 8)) k z h s
      exact ⟨hv, ht, hb, fun y => hne (.inl y)⟩

private theorem crossMap_internal (M : PortMap X Y) (z : expanded 5 (Core X))
    (internal : ∀ x : X, z ≠ crossedOld x) (s : Bool) :
    (crossMap M).valid (z, s) ∧
    (crossMap M).trusted (z, s) ∧
    (crossMap M).bit z s = s ∧
    (∀ y : Y, (crossMap M).point z ≠ crossedOld y) := by
  let m := extendMap M (Fin 8)
  let m' := extendMap m (Fin 4 × Bool)
  rcases oldVertex_or_not 5 z with ⟨u, rfl⟩ | h
  · rcases u with (x | i) | r
    · exact False.elim (internal x rfl)
    · refine ⟨(iterMap_old_valid m' 5 (.inl (.inr i)) s).mpr trivial,
        (iterMap_old_trusted m' 5 (.inl (.inr i)) s).mpr trivial,
        iterMap_old_bit m' 5 (.inl (.inr i)) s, ?_⟩
      intro y eqv
      change (iterMap m' 5).point (oldVertex 5 (.inl (.inr i))) = oldVertex 5 (.inl (.inl y)) at eqv
      rw [iterMap_old_point m' 5 (.inl (.inr i))] at eqv
      have e : (Sum.inl (.inr i) : Core Y) = .inl (.inl y) := oldVertex_inj 5 eqv
      cases e
    · refine ⟨(iterMap_old_valid m' 5 (.inr r) s).mpr trivial,
        (iterMap_old_trusted m' 5 (.inr r) s).mpr trivial,
        iterMap_old_bit m' 5 (.inr r) s, ?_⟩
      intro y eqv
      change (iterMap m' 5).point (oldVertex 5 (.inr r)) = oldVertex 5 (.inl (.inl y)) at eqv
      rw [iterMap_old_point m' 5 (.inr r)] at eqv
      have e : (Sum.inr r : Core Y) = .inl (.inl y) := oldVertex_inj 5 eqv
      cases e
  · obtain ⟨hv, ht, hb, hne⟩ := iterMap_nonold m' 5 z h s
    exact ⟨hv, ht, hb, fun y => hne (.inl (.inl y))⟩

private theorem crossMap_exhaust (M : PortMap X Y) (w : expanded 5 (Core Y)) :
    (∃ y : Y, w = crossedOld y) ∨
    (∃ z : expanded 5 (Core X), (∀ x : X, z ≠ crossedOld x) ∧ w = (crossMap M).point z) := by
  let m := extendMap M (Fin 8)
  let m' := extendMap m (Fin 4 × Bool)
  rcases iterMap_exhaust m' 5 w with ⟨v, rfl⟩ | ⟨z, hz, rfl⟩
  · rcases v with (y | i) | r
    · exact Or.inl ⟨y, rfl⟩
    · refine Or.inr ⟨oldVertex 5 (.inl (.inr i)), ?_, ?_⟩
      · intro x eqv
        have e : (Sum.inl (.inr i) : Core X) = .inl (.inl x) := oldVertex_inj 5 eqv
        cases e
      · exact (iterMap_old_point m' 5 (.inl (.inr i))).symm
    · refine Or.inr ⟨oldVertex 5 (.inr r), ?_, ?_⟩
      · intro x eqv
        have e : (Sum.inr r : Core X) = .inl (.inl x) := oldVertex_inj 5 eqv
        cases e
      · exact (iterMap_old_point m' 5 (.inr r)).symm
  · exact Or.inr ⟨z, fun x eqv => hz (.inl (.inl x)) eqv, rfl⟩

theorem mappedBasedMap_internal [DecidableEq W] (g : SlotGraph W) (f : V → W) (op : Patch V)
    (sep : Separated (op.map f)) {x : (templateExpansion op).Vertex} (hi : IsInternal op x)
    (s : Bool) :
    (mappedBasedMap g f op sep).valid (x, s) ∧
    (mappedBasedMap g f op sep).trusted (x, s) ∧
    (mappedBasedMap g f op sep).bit x s = s ∧
    (∀ u : W, (mappedBasedMap g f op sep).point x ≠ (install g (op.map f)).original u) := by
  cases op with
  | single a =>
    cases x with
    | inl k => exact False.elim (hi k rfl)
    | inr i => exact ⟨trivial, trivial, rfl, fun u eqv => by cases eqv⟩
  | crossing a b =>
    exact crossMap_internal (terminals (k := 3) g (fourSlots _ _) sep) x hi s

theorem mappedBasedMap_internal_inj [DecidableEq W] (g : SlotGraph W) (f : V → W) (op : Patch V)
    (sep : Separated (op.map f)) {x y : (templateExpansion op).Vertex}
    (hx : IsInternal op x) (hy : IsInternal op y)
    (eqv : (mappedBasedMap g f op sep).point x = (mappedBasedMap g f op sep).point y) :
    x = y := by
  have hx' := mappedBasedMap_internal g f op sep hx false
  have hy' := mappedBasedMap_internal g f op sep hy false
  have tagEq :
      ((mappedBasedMap g f op sep).point x, (mappedBasedMap g f op sep).bit x false) =
      ((mappedBasedMap g f op sep).point y, (mappedBasedMap g f op sep).bit y false) :=
    Prod.ext eqv (hx'.2.2.1.trans hy'.2.2.1.symm)
  exact congrArg Prod.fst ((mappedBasedMap g f op sep).inject (x, false) (y, false) hx'.1 hy'.1 tagEq)

theorem install_vertex_cases [DecidableEq W] (g : SlotGraph W) (f : V → W) (op : Patch V)
    (sep : Separated (op.map f)) (y : (install g (op.map f)).Vertex) :
    (∃ u : W, y = (install g (op.map f)).original u) ∨
    (∃ x : (templateExpansion op).Vertex,
      IsInternal op x ∧ y = (mappedBasedMap g f op sep).point x) := by
  cases op with
  | single a =>
    cases y with
    | inl u => exact Or.inl ⟨u, rfl⟩
    | inr i => exact Or.inr ⟨.inr i, (by intro k eqv; cases eqv), rfl⟩
  | crossing a b =>
    exact crossMap_exhaust (terminals (k := 3) g (fourSlots _ _) sep) y

private theorem stubPair_src {op : Patch V} (i : Fin (slotCount op + 1)) :
    stubPair (srcStub (op := op) i) = i :=
  Fin.ext (by change (2 * i.val) / 2 = i.val; omega)

private theorem stubPair_dst {op : Patch V} (i : Fin (slotCount op + 1)) :
    stubPair (dstStub (op := op) i) = i :=
  Fin.ext (by change (2 * i.val + 1) / 2 = i.val; omega)

theorem mappedBasedMap_srcStub [DecidableEq W] (g : SlotGraph W) (f : V → W) (op : Patch V)
    (sep : Separated (op.map f)) (i : Fin (slotCount op + 1)) :
    (mappedBasedMap g f op sep).point ((templateExpansion op).original (srcStub i)) =
      (install g (op.map f)).original (mappedSlot f op i).1 ∧
    (mappedBasedMap g f op sep).bit ((templateExpansion op).original (srcStub i)) false =
      (mappedSlot f op i).2 ∧
    (mappedBasedMap g f op sep).valid ((templateExpansion op).original (srcStub i), false) := by
  have even : (2 * i.val) % 2 = 0 := by omega
  cases op with
  | single a =>
    have hs : patchSlots ((Patch.single a).map f) i = mappedSlot f (.single a) i :=
      (mappedSlot_single f a i).symm
    refine ⟨?_, ?_, ⟨even, rfl⟩⟩
    · change Sum.inl (if (2 * i.val) % 2 = 0 then (patchSlots ((Patch.single a).map f) (stubPair (srcStub (op := .single a) i))).1 else _) = _
      rw [if_pos even, stubPair_src (op := .single a) i, hs]; rfl
    · change (patchSlots ((Patch.single a).map f) (stubPair (srcStub (op := .single a) i))).2 = _
      rw [stubPair_src (op := .single a) i, hs]
  | crossing a b =>
    have hs : patchSlots ((Patch.crossing a b).map f) i = mappedSlot f (.crossing a b) i :=
      (mappedSlot_crossing f a b i).symm
    let t := terminals (k := 3) g (fourSlots ((f a.1.1, a.1.2), (f a.2.1, a.2.2))
      ((f b.1.1, b.1.2), (f b.2.1, b.2.2))) sep
    let m' := extendMap (extendMap t (Fin 8)) (Fin 4 × Bool)
    have hp : (crossMap t).point (crossedOld (srcStub i)) = crossedOld (t.point (srcStub i)) :=
      iterMap_old_point m' 5 (.inl (.inl (srcStub i)))
    have hb : (crossMap t).bit (crossedOld (srcStub i)) false = t.bit (srcStub i) false :=
      iterMap_old_bit m' 5 (.inl (.inl (srcStub i))) false
    have hv : (crossMap t).valid (crossedOld (srcStub i), false) ↔ t.valid (srcStub i, false) :=
      iterMap_old_valid m' 5 (.inl (.inl (srcStub i))) false
    have tp : t.point (srcStub i) = (mappedSlot f (.crossing a b) i).1 := by
      change (if (2 * i.val) % 2 = 0 then (patchSlots ((Patch.crossing a b).map f) (stubPair (srcStub (op := .crossing a b) i))).1 else _) = _
      rw [if_pos even, stubPair_src (op := .crossing a b) i, hs]
    have tb : t.bit (srcStub i) false = (mappedSlot f (.crossing a b) i).2 := by
      change (patchSlots ((Patch.crossing a b).map f) (stubPair (srcStub (op := .crossing a b) i))).2 = _
      rw [stubPair_src (op := .crossing a b) i, hs]
    exact ⟨hp.trans (congrArg crossedOld tp), hb.trans tb, hv.mpr ⟨even, rfl⟩⟩

theorem mappedBasedMap_dstStub [DecidableEq W] (g : SlotGraph W) (f : V → W) (op : Patch V)
    (sep : Separated (op.map f)) (i : Fin (slotCount op + 1)) :
    (mappedBasedMap g f op sep).point ((templateExpansion op).original (dstStub i)) =
      (install g (op.map f)).original (g.dest (mappedSlot f op i).1 (mappedSlot f op i).2) := by
  have odd : (2 * i.val + 1) % 2 ≠ 0 := by omega
  cases op with
  | single a =>
    have hs : patchSlots ((Patch.single a).map f) i = mappedSlot f (.single a) i :=
      (mappedSlot_single f a i).symm
    change Sum.inl (if (2 * i.val + 1) % 2 = 0 then _ else
      g.dest (patchSlots ((Patch.single a).map f) (stubPair (dstStub (op := .single a) i))).1
        (patchSlots ((Patch.single a).map f) (stubPair (dstStub (op := .single a) i))).2) = _
    rw [if_neg odd, stubPair_dst (op := .single a) i, hs]; rfl
  | crossing a b =>
    have hs : patchSlots ((Patch.crossing a b).map f) i = mappedSlot f (.crossing a b) i :=
      (mappedSlot_crossing f a b i).symm
    let t := terminals (k := 3) g (fourSlots ((f a.1.1, a.1.2), (f a.2.1, a.2.2))
      ((f b.1.1, b.1.2), (f b.2.1, b.2.2))) sep
    let m' := extendMap (extendMap t (Fin 8)) (Fin 4 × Bool)
    have hp : (crossMap t).point (crossedOld (dstStub i)) = crossedOld (t.point (dstStub i)) :=
      iterMap_old_point m' 5 (.inl (.inl (dstStub i)))
    have tp : t.point (dstStub i) = g.dest (mappedSlot f (.crossing a b) i).1
        (mappedSlot f (.crossing a b) i).2 := by
      change (if (2 * i.val + 1) % 2 = 0 then _ else
        g.dest (patchSlots ((Patch.crossing a b).map f) (stubPair (dstStub (op := .crossing a b) i))).1
          (patchSlots ((Patch.crossing a b).map f) (stubPair (dstStub (op := .crossing a b) i))).2) = _
      rw [if_neg odd, stubPair_dst (op := .crossing a b) i, hs]
    exact hp.trans (congrArg crossedOld tp)

/-! ### Per-step embedded template morphism `stepPortMap` across `patchProgram` -/

private theorem sepRest_of_cons [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (op : Patch V) (rest : List (Patch V)) (sep : ∀ op' ∈ op :: rest, Separated (op'.map loc)) :
    ∀ op' ∈ rest, Separated (op'.map ((install g (op.map loc)).original ∘ loc)) :=
  fun op' h' =>
    separated_map_comp loc (install g (op.map loc)).original
      (fun e => (install g (op.map loc)).injective e) op' (sep op' (List.mem_cons_of_mem _ h'))

def stepPortMap [DecidableEq W] (g : SlotGraph W) (loc : V → W) :
    (ops : List (Patch V)) → (∀ op ∈ ops, Separated (op.map loc)) →
    (k : Fin ops.length) →
    PortMap (templateExpansion (ops.get k)).Vertex (patchProgram g loc ops).Vertex
  | [], _, k => Fin.elim0 k
  | op :: rest, sep, k =>
    let a := install g (op.map loc)
    letI := a.decEq
    have sep₀ : Separated (op.map loc) := sep op (List.mem_cons_self ..)
    have sepR := sepRest_of_cons g loc op rest sep
    Fin.cases
      (motive := fun k => PortMap (templateExpansion ((op :: rest).get k)).Vertex
        (patchProgram g loc (op :: rest)).Vertex)
      (liftPortMap a.graph (a.original ∘ loc) rest (mappedBasedMap g loc op sep₀))
      (fun j => stepPortMap a.graph (a.original ∘ loc) rest sepR j)
      k

theorem stepPortMap_agrees [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc)) (k : Fin ops.length) :
    (stepPortMap g loc ops sep k).Agrees
      (templateExpansion (ops.get k)).graph (patchProgram g loc ops).graph := by
  match ops with
  | [] => exact Fin.elim0 k
  | op :: rest =>
    let a := install g (op.map loc)
    letI := a.decEq
    have sep₀ : Separated (op.map loc) := sep op (List.mem_cons_self ..)
    have sepR := sepRest_of_cons g loc op rest sep
    refine Fin.cases ?_ (fun j => ?_) k
    · exact liftPortMap_agrees a.graph (a.original ∘ loc) rest
        (mappedBasedMap g loc op sep₀) (mappedBasedMap_agrees g loc op sep₀)
    · exact stepPortMap_agrees a.graph (a.original ∘ loc) rest sepR j

theorem stepPortMap_internal [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc)) (k : Fin ops.length)
    {x : (templateExpansion (ops.get k)).Vertex} (hi : IsInternal (ops.get k) x) (s : Bool) :
    (stepPortMap g loc ops sep k).valid (x, s) ∧
    (stepPortMap g loc ops sep k).trusted (x, s) ∧
    (stepPortMap g loc ops sep k).bit x s = s ∧
    (∀ u : W, (stepPortMap g loc ops sep k).point x ≠ (patchProgram g loc ops).original u) := by
  match ops with
  | [] => exact Fin.elim0 k
  | op :: rest =>
    let a := install g (op.map loc)
    letI := a.decEq
    let b := patchProgram a.graph (a.original ∘ loc) rest
    have sep₀ : Separated (op.map loc) := sep op (List.mem_cons_self ..)
    have sepR := sepRest_of_cons g loc op rest sep
    revert x hi
    refine Fin.cases ?_ (fun j => ?_) k
    · intro x hi
      obtain ⟨hv, ht, hb, hne⟩ := mappedBasedMap_internal g loc op sep₀ hi s
      refine ⟨⟨hv, fun op' _ i eqv => ?_⟩, ht, hb, fun u eqv => ?_⟩
      · exact hne (mappedSlot loc op' i).1 (congrArg Prod.fst eqv)
      · exact hne u (b.injective eqv)
    · intro x hi
      obtain ⟨hv, ht, hb, hne⟩ := stepPortMap_internal a.graph (a.original ∘ loc) rest sepR j hi s
      exact ⟨hv, ht, hb, fun u => hne (a.original u)⟩

theorem stepPortMap_internal_dest [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc)) (k : Fin ops.length)
    {x : (templateExpansion (ops.get k)).Vertex} (hi : IsInternal (ops.get k) x) (s : Bool) :
    (patchProgram g loc ops).graph.dest ((stepPortMap g loc ops sep k).point x) s =
      (stepPortMap g loc ops sep k).point ((templateExpansion (ops.get k)).graph.dest x s) := by
  obtain ⟨hv, _, hb, _⟩ := stepPortMap_internal g loc ops sep k hi s
  have d := (stepPortMap_agrees g loc ops sep k).dest (x, s) hv
  simpa only [hb] using d

theorem stepPortMap_internal_enabled [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc)) (k : Fin ops.length)
    {x : (templateExpansion (ops.get k)).Vertex} (hi : IsInternal (ops.get k) x) (s : Bool) :
    (patchProgram g loc ops).graph.enabled ((stepPortMap g loc ops sep k).point x) s =
      (templateExpansion (ops.get k)).graph.enabled x s := by
  obtain ⟨_, ht, hb, _⟩ := stepPortMap_internal g loc ops sep k hi s
  have e := (stepPortMap_agrees g loc ops sep k).enabled (x, s) ht
  simpa only [hb] using e

theorem stepPortMap_srcStub [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc)) (k : Fin ops.length)
    (i : Fin (slotCount (ops.get k) + 1)) :
    (stepPortMap g loc ops sep k).point ((templateExpansion (ops.get k)).original (srcStub i)) =
      (patchProgram g loc ops).original (mappedSlot loc (ops.get k) i).1 ∧
    (stepPortMap g loc ops sep k).bit ((templateExpansion (ops.get k)).original (srcStub i)) false =
      (mappedSlot loc (ops.get k) i).2 := by
  match ops with
  | [] => exact Fin.elim0 k
  | op :: rest =>
    let a := install g (op.map loc)
    letI := a.decEq
    let b := patchProgram a.graph (a.original ∘ loc) rest
    have sep₀ : Separated (op.map loc) := sep op (List.mem_cons_self ..)
    have sepR := sepRest_of_cons g loc op rest sep
    revert i
    refine Fin.cases ?_ (fun j => ?_) k
    · intro i
      obtain ⟨hp, hb, _⟩ := mappedBasedMap_srcStub g loc op sep₀ i
      exact ⟨congrArg b.original hp, hb⟩
    · intro i
      exact stepPortMap_srcStub a.graph (a.original ∘ loc) rest sepR j i

theorem stepPortMap_internal_inj [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    (k₁ k₂ : Fin ops.length)
    {x₁ : (templateExpansion (ops.get k₁)).Vertex}
    {x₂ : (templateExpansion (ops.get k₂)).Vertex}
    (h₁ : IsInternal (ops.get k₁) x₁) (h₂ : IsInternal (ops.get k₂) x₂)
    (eqv : (stepPortMap g loc ops sep k₁).point x₁ = (stepPortMap g loc ops sep k₂).point x₂) :
    ∃ h : k₁ = k₂, h ▸ x₁ = x₂ := by
  match ops with
  | [] => exact Fin.elim0 k₁
  | op :: rest =>
    let a := install g (op.map loc)
    letI := a.decEq
    let b := patchProgram a.graph (a.original ∘ loc) rest
    have sep₀ : Separated (op.map loc) := sep op (List.mem_cons_self ..)
    have sepR := sepRest_of_cons g loc op rest sep
    revert x₁ x₂ h₁ h₂ eqv
    refine Fin.cases ?_ (fun j₁ => ?_) k₁
    · refine Fin.cases ?_ (fun j₂ => ?_) k₂
      · intro x₁ x₂ h₁ h₂ eqv
        have eqA := b.injective eqv
        exact ⟨rfl, mappedBasedMap_internal_inj g loc op sep₀ h₁ h₂ eqA⟩
      · intro x₁ x₂ _ h₂ eqv
        have ne := (stepPortMap_internal a.graph (a.original ∘ loc) rest sepR j₂ h₂ false).2.2.2
          ((mappedBasedMap g loc op sep₀).point x₁)
        exact False.elim (ne eqv.symm)
    · refine Fin.cases ?_ (fun j₂ => ?_) k₂
      · intro x₁ x₂ h₁ _ eqv
        have ne := (stepPortMap_internal a.graph (a.original ∘ loc) rest sepR j₁ h₁ false).2.2.2
          ((mappedBasedMap g loc op sep₀).point x₂)
        exact False.elim (ne eqv)
      · intro x₁ x₂ h₁ h₂ eqv
        obtain ⟨hj, hx⟩ := stepPortMap_internal_inj a.graph (a.original ∘ loc) rest sepR j₁ j₂ h₁ h₂ eqv
        subst hj
        exact ⟨rfl, hx⟩

theorem program_vertex_cases [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    (y : (patchProgram g loc ops).Vertex) :
    (∃ u : W, y = (patchProgram g loc ops).original u) ∨
    (∃ (k : Fin ops.length) (x : (templateExpansion (ops.get k)).Vertex),
      IsInternal (ops.get k) x ∧ y = (stepPortMap g loc ops sep k).point x) := by
  match ops with
  | [] => exact Or.inl ⟨y, rfl⟩
  | op :: rest =>
    let a := install g (op.map loc)
    letI := a.decEq
    let b := patchProgram a.graph (a.original ∘ loc) rest
    have sep₀ : Separated (op.map loc) := sep op (List.mem_cons_self ..)
    have sepR := sepRest_of_cons g loc op rest sep
    rcases program_vertex_cases a.graph (a.original ∘ loc) rest sepR y with ⟨w, rfl⟩ | ⟨j, x, hx, rfl⟩
    · rcases install_vertex_cases g loc op sep₀ w with ⟨u, rfl⟩ | ⟨x, hx, rfl⟩
      · exact Or.inl ⟨u, rfl⟩
      · exact Or.inr ⟨⟨0, Nat.succ_pos _⟩, x, hx, rfl⟩
    · exact Or.inr ⟨j.succ, x, hx, rfl⟩

/-! ### Slot hits, attachments, and accumulated edge chains -/

/-- One occurrence of a slot inside a patch program: step index and port index. -/
structure SlotHit (ops : List (Patch V)) where
  index : Fin ops.length
  port : Fin (slotCount (ops.get index) + 1)

/-- One gadget attachment along a split slot: entering at `entry` and leaving via `exit`. -/
structure SlotAttachment (V : Type) where
  entry : V
  exit : Tag V

/-- Directed segments `(sourceSlot, destinationVertex)` along a split slot,
    given attachments in physical source-to-destination order. -/
def slotChain (src : Tag V) : List (SlotAttachment V) → V → List (Tag V × V)
  | [], dst => [(src, dst)]
  | a :: rest, dst => (src, a.entry) :: slotChain a.exit rest dst

theorem slotChain_prepend (src : Tag V) (installed : List (SlotAttachment V))
    (z : SlotAttachment V) (dst : V) :
    slotChain src (installed ++ [z]).reverse dst =
      (src, z.entry) :: slotChain z.exit installed.reverse dst := by
  simp [slotChain]

theorem slotChain_split (src : Tag V) (xs : List (SlotAttachment V))
    (a : SlotAttachment V) (ys : List (SlotAttachment V)) (dst : V) :
    slotChain src (xs ++ a :: ys) dst =
      slotChain src xs a.entry ++ slotChain a.exit ys dst := by
  induction xs generalizing src with
  | nil => rfl
  | cons x xs ih => simp [slotChain, ih]

theorem slotChain_snoc (src : Tag V) (xs : List (SlotAttachment V))
    (a : SlotAttachment V) (dst : V) :
    slotChain src (xs ++ [a]) dst =
      slotChain src xs a.entry ++ [(a.exit, dst)] :=
  slotChain_split src xs a [] dst

def slotChainTarget (xs : List (SlotAttachment V)) (dst : V) : V :=
  match xs with
  | [] => dst
  | a :: _ => a.entry

theorem slotChain_head_mem (src : Tag V) (xs : List (SlotAttachment V)) (dst : V) :
    (src, slotChainTarget xs dst) ∈ slotChain src xs dst := by
  cases xs <;> simp [slotChain, slotChainTarget]

def findMappedPort [DecidableEq W] (loc : V → W) (op : Patch V) (t : Tag W) :
    Option (Fin (slotCount op + 1)) :=
  (List.finRange (slotCount op + 1)).find? (fun i => decide (mappedSlot loc op i = t))

theorem findMappedPort_eq_some [DecidableEq W] (loc : V → W) (op : Patch V) (t : Tag W)
    {i : Fin (slotCount op + 1)} (h : findMappedPort loc op t = some i) :
    mappedSlot loc op i = t :=
  of_decide_eq_true (List.find?_some (p := fun j => decide (mappedSlot loc op j = t)) h)

theorem findMappedPort_eq_none [DecidableEq W] (loc : V → W) (op : Patch V) (t : Tag W)
    (h : findMappedPort loc op t = none) (i : Fin (slotCount op + 1)) :
    t ≠ mappedSlot loc op i := by
  intro eqv
  have bad := List.find?_eq_none.mp h i (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact bad (decide_eq_true eqv.symm)

theorem findMappedPort_of_eq [DecidableEq W] (loc : V → W) (op : Patch V)
    (sep : Separated (op.map loc)) (i : Fin (slotCount op + 1)) :
    findMappedPort loc op (mappedSlot loc op i) = some i := by
  cases h : findMappedPort loc op (mappedSlot loc op i) with
  | none => exact False.elim (findMappedPort_eq_none loc op _ h i rfl)
  | some j =>
    have eqv := findMappedPort_eq_some loc op _ h
    cases op with
    | single a =>
      rw [mappedSlot_single, mappedSlot_single] at eqv
      exact congrArg some (sep j i eqv)
    | crossing a b =>
      rw [mappedSlot_crossing, mappedSlot_crossing] at eqv
      exact congrArg some (sep j i eqv)

theorem findMappedPort_comp [DecidableEq W] [DecidableEq Z] (loc : V → W) (h : W → Z)
    (inj : ∀ {x y}, h x = h y → x = y) (op : Patch V) (t : Tag W) :
    findMappedPort (h ∘ loc) op (h t.1, t.2) = findMappedPort loc op t := by
  unfold findMappedPort
  congr 1
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, mappedSlot_comp]
  constructor
  · intro eqv; exact Prod.ext (inj (congrArg Prod.fst eqv)) (congrArg (Prod.snd : Tag Z → Bool) eqv)
  · intro eqv; rw [eqv]

/-- All hits of a slot `t` along `ops` in installation order. -/
def slotHits [DecidableEq W] (loc : V → W) :
    (ops : List (Patch V)) → Tag W → List (SlotHit ops)
  | [], _ => []
  | op :: rest, t =>
    let tail := (slotHits loc rest t).map (fun h => ⟨h.index.succ, h.port⟩)
    match findMappedPort loc op t with
    | none => tail
    | some i => ⟨⟨0, Nat.succ_pos _⟩, i⟩ :: tail

theorem slotHits_comp [DecidableEq W] [DecidableEq Z] (loc : V → W) (h : W → Z)
    (inj : ∀ {x y}, h x = h y → x = y) (ops : List (Patch V)) (t : Tag W) :
    slotHits (h ∘ loc) ops (h t.1, t.2) = slotHits loc ops t := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [slotHits, findMappedPort_comp loc h inj op t, ih]

theorem slotHits_mem_iff [DecidableEq W] (loc : V → W) (ops : List (Patch V))
    (sep : ∀ op ∈ ops, Separated (op.map loc)) (t : Tag W) (h : SlotHit ops) :
    h ∈ slotHits loc ops t ↔ mappedSlot loc (ops.get h.index) h.port = t := by
  match ops with
  | [] => exact Fin.elim0 h.index
  | op :: rest =>
    rcases h with ⟨k, i⟩
    have sep₀ : Separated (op.map loc) := sep op (List.mem_cons_self ..)
    have sepR : ∀ op' ∈ rest, Separated (op'.map loc) :=
      fun op' h' => sep op' (List.mem_cons_of_mem _ h')
    revert i
    refine Fin.cases ?_ (fun j => ?_) k
    · intro i
      simp only [slotHits]
      cases hf : findMappedPort loc op t with
      | none =>
        constructor
        · intro mem
          obtain ⟨h', _, eqv⟩ := List.mem_map.mp mem
          exact absurd (congrArg SlotHit.index eqv) (Fin.succ_ne_zero _)
        · intro eqv
          exact False.elim (findMappedPort_eq_none loc op t hf i eqv.symm)
      | some i₀ =>
        constructor
        · intro mem
          rcases List.mem_cons.mp mem with eqv | tailMem
          · cases eqv
            exact findMappedPort_eq_some loc op t hf
          · obtain ⟨h', _, eqv⟩ := List.mem_map.mp tailMem
            exact absurd (congrArg SlotHit.index eqv) (Fin.succ_ne_zero _)
        · intro eqv
          have same : some i₀ = some i := hf.symm.trans (eqv ▸ findMappedPort_of_eq loc op sep₀ i)
          cases same
          exact List.mem_cons_self ..
    · intro i
      have ih := slotHits_mem_iff loc rest sepR t ⟨j, i⟩
      simp only [slotHits]
      have tailIff :
          (⟨j.succ, i⟩ : SlotHit (op :: rest)) ∈
            (slotHits loc rest t).map (fun h => (⟨h.index.succ, h.port⟩ : SlotHit (op :: rest))) ↔
          (⟨j, i⟩ : SlotHit rest) ∈ slotHits loc rest t := by
        constructor
        · intro mem
          obtain ⟨⟨j', i'⟩, hm, eqv⟩ := List.mem_map.mp mem
          have hj : j' = j := Fin.ext (Nat.succ.inj (congrArg (fun h : SlotHit (op :: rest) => h.index.val) eqv))
          subst hj
          have hi : i' = i := by cases eqv; rfl
          subst hi
          exact hm
        · intro mem
          exact List.mem_map.mpr ⟨⟨j, i⟩, mem, rfl⟩
      cases hf : findMappedPort loc op t with
      | none => exact tailIff.trans ih
      | some i₀ =>
        constructor
        · intro mem
          rcases List.mem_cons.mp mem with eqv | tm
          · exact absurd (congrArg (fun h : SlotHit (op :: rest) => h.index.val) eqv) (Nat.succ_ne_zero _)
          · exact ih.mp (tailIff.mp tm)
        · intro eqv
          exact List.mem_cons_of_mem _ (tailIff.mpr (ih.mpr eqv))

theorem slotHits_indices_sorted [DecidableEq W] (loc : V → W) (ops : List (Patch V)) (t : Tag W) :
    ((slotHits loc ops t).map (fun h => h.index.val)).Pairwise (· < ·) := by
  induction ops with
  | nil => exact List.Pairwise.nil
  | cons op rest ih =>
    have lifted :
        (((slotHits loc rest t).map (fun h => (⟨h.index.succ, h.port⟩ : SlotHit (op :: rest)))).map
          (fun h => h.index.val)).Pairwise (· < ·) := by
      have eq :
          (((slotHits loc rest t).map (fun h => (⟨h.index.succ, h.port⟩ : SlotHit (op :: rest)))).map
            (fun h => h.index.val)) =
          ((slotHits loc rest t).map (fun h => h.index.val)).map (· + 1) := by
        simp [List.map_map, Function.comp_def]
      rw [eq]
      exact List.pairwise_map.mpr (ih.imp (fun h => Nat.add_lt_add_right h 1))
    simp only [slotHits]
    cases findMappedPort loc op t with
    | none => exact lifted
    | some i =>
      refine List.pairwise_cons.mpr ⟨?_, lifted⟩
      intro x hx
      obtain ⟨h', _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨h'', _, rfl⟩ := List.mem_map.mp (by assumption : h' ∈ _)
      exact Nat.succ_pos _

theorem slotHits_eq_filterMap [DecidableEq W] (loc : V → W) (ops : List (Patch V)) (t : Tag W) :
    slotHits loc ops t =
      (List.finRange ops.length).filterMap (fun k =>
        (findMappedPort loc (ops.get k) t).map (SlotHit.mk k)) := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [slotHits, List.length_cons, List.finRange_succ, List.filterMap_cons,
      List.filterMap_map, Function.comp_def, List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ]
    have tailEq :
        (slotHits loc rest t).map (fun h => (⟨h.index.succ, h.port⟩ : SlotHit (op :: rest))) =
        (List.finRange rest.length).filterMap (fun k =>
          (findMappedPort loc (rest.get k) t).map (fun p => (⟨k.succ, p⟩ : SlotHit (op :: rest)))) := by
      rw [ih, List.map_filterMap]
      congr 1
      funext k
      cases findMappedPort loc (rest.get k) t <;> rfl
    rw [tailEq]
    cases findMappedPort loc op t <;> rfl

/-- The actual entry vertex and exit slot of a single hit in `(patchProgram g loc ops).Vertex`. -/
def hitAttachment [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    (h : SlotHit ops) : SlotAttachment (patchProgram g loc ops).Vertex where
  entry := (stepPortMap g loc ops sep h.index).point (entryVertex (ops.get h.index) h.port)
  exit :=
    ((stepPortMap g loc ops sep h.index).point (exitSlot (ops.get h.index) h.port).1,
     (exitSlot (ops.get h.index) h.port).2)

/-- All gadget attachments along original slot `t`, in installation order.
    Reversing this list gives physical source-to-destination order along `t`. -/
def slotAttachments [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    (t : Tag W) : List (SlotAttachment (patchProgram g loc ops).Vertex) :=
  (slotHits loc ops t).map (hitAttachment g loc ops sep)

private theorem slotAttachments_cons [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (op : Patch V) (rest : List (Patch V))
    (sep : ∀ op' ∈ op :: rest, Separated (op'.map loc)) (t : Tag W) :
    let a := install g (op.map loc)
    letI := a.decEq
    let sepR := sepRest_of_cons g loc op rest sep
    slotAttachments g loc (op :: rest) sep t =
      match findMappedPort loc op t with
      | none => slotAttachments a.graph (a.original ∘ loc) rest sepR (a.original t.1, t.2)
      | some i =>
        hitAttachment g loc (op :: rest) sep ⟨⟨0, Nat.succ_pos _⟩, i⟩ ::
          slotAttachments a.graph (a.original ∘ loc) rest sepR (a.original t.1, t.2) := by
  let a := install g (op.map loc)
  letI := a.decEq
  let sepR := sepRest_of_cons g loc op rest sep
  have hHits : slotHits (a.original ∘ loc) rest (a.original t.1, t.2) = slotHits loc rest t :=
    slotHits_comp loc a.original (fun e => a.injective e) rest t
  have hTail :
      ((slotHits loc rest t).map (fun h => (⟨h.index.succ, h.port⟩ : SlotHit (op :: rest)))).map
        (hitAttachment g loc (op :: rest) sep) =
      slotAttachments a.graph (a.original ∘ loc) rest sepR (a.original t.1, t.2) := by
    rw [slotAttachments, hHits, List.map_map]
    rfl
  dsimp only [slotAttachments, slotHits]
  cases findMappedPort loc op t with
  | none => exact hTail
  | some i => exact congrArg (List.cons _) hTail

/-- Main accumulated edge-chain theorem for `patchProgram`:
    for an arbitrary original slot `t : Tag W` and arbitrary multiplicity of operations
    in `ops` hitting `t`, every directed segment along `slotChain` (in reversed installation
    order, from `(P.original t.1, t.2)` through every gadget's entry/exit to `P.original (g.dest t.1 t.2)`)
    is an actual destination edge of `(patchProgram g loc ops).graph`. -/
theorem program_slot_chain [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc)) (t : Tag W) :
    let P := patchProgram g loc ops
    ∀ seg ∈ slotChain (P.original t.1, t.2) (slotAttachments g loc ops sep t).reverse
        (P.original (g.dest t.1 t.2)),
      P.graph.dest seg.1.1 seg.1.2 = seg.2 := by
  match ops with
  | [] =>
    dsimp only
    intro seg hseg
    have eqv : seg = (t, g.dest t.1 t.2) := by simpa [slotAttachments, slotHits, slotChain] using hseg
    subst eqv
    rfl
  | op :: rest =>
    let a := install g (op.map loc)
    letI := a.decEq
    let b := patchProgram a.graph (a.original ∘ loc) rest
    have sep₀ : Separated (op.map loc) := sep op (List.mem_cons_self ..)
    have sepR := sepRest_of_cons g loc op rest sep
    have ih := program_slot_chain a.graph (a.original ∘ loc) rest sepR (a.original t.1, t.2)
    have consEq := slotAttachments_cons g loc op rest sep t
    dsimp only at ih consEq ⊢
    rw [consEq]
    cases hf : findMappedPort loc op t with
    | none =>
      have unch : a.graph.dest (a.original t.1) t.2 = a.original (g.dest t.1 t.2) :=
        install_mapped_unchanged g loc op t (findMappedPort_eq_none loc op t hf)
      simpa only [unch] using ih
    | some i =>
      let idx0 : Fin (op :: rest).length := ⟨0, Nat.succ_pos _⟩
      have ht : mappedSlot loc op i = t := findMappedPort_eq_some loc op t hf
      -- Step 1: `a.graph.dest (a.original t.1) t.2` enters gadget `op` at port `i`, via `template_correct`.
      have enterStep :
          a.graph.dest (a.original t.1) t.2 =
            (mappedBasedMap g loc op sep₀).point (entryVertex op i) := by
        obtain ⟨hp, hb, hv⟩ := mappedBasedMap_srcStub g loc op sep₀ i
        have ok := (mappedBasedMap_agrees g loc op sep₀).dest ((templateExpansion op).original (srcStub i), false) hv
        rw [hp, hb, ht] at ok
        exact ok
      -- Step 2: exiting gadget `op` at port `i` stays untouched in `rest` and lands on `P.original (g.dest t.1 t.2)`.
      have exitStep :
          b.graph.dest
            ((hitAttachment g loc (op :: rest) sep ⟨idx0, i⟩).exit.1)
            ((hitAttachment g loc (op :: rest) sep ⟨idx0, i⟩).exit.2) =
          b.original (a.original (g.dest t.1 t.2)) := by
        have hInt := stepPortMap_internal_dest g loc (op :: rest) sep idx0
          (exitSlot_internal op i) (exitSlot op i).2
        change b.graph.dest _ _ =
          (stepPortMap g loc (op :: rest) sep idx0).point
            ((templateExpansion op).graph.dest (exitSlot op i).1 (exitSlot op i).2) at hInt
        rw [exitSlot_dest op i] at hInt
        have dstEq := mappedBasedMap_dstStub g loc op sep₀ i
        rw [ht] at dstEq
        exact hInt.trans (congrArg b.original dstEq)
      -- Step 3: combine IH (all later hits ending at `att₀.entry`) with `exitStep`.
      rw [List.reverse_cons, slotChain_snoc]
      intro seg hseg
      rcases List.mem_append.mp hseg with front | last
      · have ih' := ih seg
        have entryEq :
            b.original (a.graph.dest (a.original t.1) t.2) =
              (hitAttachment g loc (op :: rest) sep ⟨idx0, i⟩).entry :=
          congrArg b.original enterStep
        rw [entryEq] at ih'
        exact ih' front
      · have eqv : seg = ((hitAttachment g loc (op :: rest) sep ⟨idx0, i⟩).exit,
            b.original (a.original (g.dest t.1 t.2))) := List.mem_singleton.mp last
        subst eqv
        exact exitStep

/-- Every attachment exit along `slotAttachments` is enabled in `(patchProgram g loc ops).graph`. -/
theorem program_slot_attachments_enabled [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc)) (t : Tag W)
    {att : SlotAttachment (patchProgram g loc ops).Vertex}
    (mem : att ∈ slotAttachments g loc ops sep t) :
    (patchProgram g loc ops).graph.enabled att.exit.1 att.exit.2 = true := by
  obtain ⟨h, _, rfl⟩ := List.mem_map.mp mem
  exact (stepPortMap_internal_enabled g loc ops sep h.index
    (exitSlot_internal (ops.get h.index) h.port) (exitSlot (ops.get h.index) h.port).2).trans
    (exitSlot_enabled (ops.get h.index) h.port)

/-- If the original slot `t` is enabled in `g`, every segment of `slotChain` is an enabled
    directed arc of `(patchProgram g loc ops).graph`. -/
theorem program_slot_chain_adj [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc)) (t : Tag W)
    (live : g.enabled t.1 t.2 = true) :
    let P := patchProgram g loc ops
    ∀ seg ∈ slotChain (P.original t.1, t.2) (slotAttachments g loc ops sep t).reverse
        (P.original (g.dest t.1 t.2)),
      P.graph.enabled seg.1.1 seg.1.2 = true ∧ P.graph.dest seg.1.1 seg.1.2 = seg.2 := by
  intro P seg hseg
  refine ⟨?_, program_slot_chain g loc ops sep t seg hseg⟩
  have helper : ∀ (src : Tag P.Vertex) (xs : List (SlotAttachment P.Vertex)) (dst : P.Vertex),
      P.graph.enabled src.1 src.2 = true →
      (∀ a ∈ xs, P.graph.enabled a.exit.1 a.exit.2 = true) →
      ∀ s ∈ slotChain src xs dst, P.graph.enabled s.1.1 s.1.2 = true := by
    intro src xs dst hsrc hxs
    induction xs generalizing src with
    | nil =>
      intro s hs
      have eqv : s = (src, dst) := List.mem_singleton.mp hs
      subst eqv; exact hsrc
    | cons a xs ih =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl | tail
      · exact hsrc
      · exact ih a.exit (hxs a (List.mem_cons_self ..))
          (fun b hb => hxs b (List.mem_cons_of_mem _ hb)) s tail
  exact helper (P.original t.1, t.2) (slotAttachments g loc ops sep t).reverse
    (P.original (g.dest t.1 t.2))
    ((program_enabled g loc ops t).trans live)
    (fun a ha => program_slot_attachments_enabled g loc ops sep t (List.mem_reverse.mp ha))
    seg hseg

/-- Exact final target of an arbitrary original slot `t : Tag W` after `patchProgram g loc ops`:
    either the original target `P.original (g.dest t.1 t.2)` if untouched, or the entry vertex
    of the last installed attachment hitting `t`. -/
theorem program_slot_dest [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc)) (t : Tag W) :
    let P := patchProgram g loc ops
    P.graph.dest (P.original t.1) t.2 =
      slotChainTarget (slotAttachments g loc ops sep t).reverse (P.original (g.dest t.1 t.2)) := by
  exact program_slot_chain g loc ops sep t _ (slotChain_head_mem _ _ _)

private theorem reverse_head_eq_getLast? (xs : List A) : xs.reverse.head? = xs.getLast? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.reverse_cons, List.getLast?_cons_cons] at ih ⊢
      cases hr : ys.reverse ++ [y] with
      | nil =>
        have hlen := congrArg List.length hr
        simp at hlen
      | cons z zs =>
        rw [hr] at ih
        exact ih

/-- Equivalent formulation exposing the final target of original slot `t` directly in terms of
    `(slotHits loc ops t).getLast?` and `stepPortMap`. -/
theorem program_slot_dest_last [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc)) (t : Tag W) :
    let P := patchProgram g loc ops
    P.graph.dest (P.original t.1) t.2 =
      match (slotHits loc ops t).getLast? with
      | none => P.original (g.dest t.1 t.2)
      | some h =>
        (stepPortMap g loc ops sep h.index).point (entryVertex (ops.get h.index) h.port) := by
  have base := program_slot_dest g loc ops sep t
  dsimp only at base ⊢
  rw [base]
  have eqv : (slotAttachments g loc ops sep t).reverse.head? =
      ((slotHits loc ops t).getLast?).map (hitAttachment g loc ops sep) := by
    rw [slotAttachments, ← List.map_reverse, List.head?_map, reverse_head_eq_getLast?]
  cases hr : (slotAttachments g loc ops sep t).reverse with
  | nil =>
    rw [hr] at eqv
    cases hl : (slotHits loc ops t).getLast? with
    | none => rfl
    | some h => rw [hl] at eqv; cases eqv
  | cons a rest =>
    rw [hr] at eqv
    cases hl : (slotHits loc ops t).getLast? with
    | none => rw [hl] at eqv; cases eqv
    | some h =>
      rw [hl] at eqv
      have ha : a = hitAttachment g loc ops sep h := Option.some.inj eqv
      rw [ha]; rfl

private theorem filter_lt_of_sorted_split {A : Type} (key : A → Nat)
    (before : List A) (x : A) (after : List A)
    (sorted : ((before ++ x :: after).map key).Pairwise (· < ·)) :
    (before ++ x :: after).filter (fun a => decide (key a < key x)) = before := by
  rw [List.map_append, List.map_cons] at sorted
  have hpw := List.pairwise_append.mp sorted
  have hBefore : before.filter (fun a => decide (key a < key x)) = before := by
    apply List.filter_eq_self.mpr
    intro a ha
    exact decide_eq_true (hpw.2.2 (key a) (List.mem_map.mpr ⟨a, ha, rfl⟩) (key x) (List.mem_cons_self ..))
  have hAfter : (x :: after).filter (fun a => decide (key a < key x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp
    · have hlt := (List.pairwise_cons.mp hpw.2.1).1 (key a) (List.mem_map.mpr ⟨a, hmem, rfl⟩)
      simp [Nat.not_lt.mpr (Nat.le_of_lt hlt)]
  rw [List.filter_append, hBefore, hAfter, List.append_nil]

/-- Exact destination of the odd terminal `dstStub i` (and exit slot `exitSlot _ i`) of any
    installed gadget `k : Fin ops.length` in `(patchProgram g loc ops).Vertex`:
    it lands on `P.original (g.dest t.1 t.2)` if `k` was the first operation hitting `t`,
    or on the entry vertex of the immediately preceding operation hitting `t` otherwise. -/
theorem stepPortMap_dstStub [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    (k : Fin ops.length) (i : Fin (slotCount (ops.get k) + 1)) :
    let P := patchProgram g loc ops
    let t := mappedSlot loc (ops.get k) i
    let earlier := (slotHits loc ops t).filter (fun h => decide (h.index.val < k.val))
    (stepPortMap g loc ops sep k).point ((templateExpansion (ops.get k)).original (dstStub i)) =
      match earlier.getLast? with
      | none => P.original (g.dest t.1 t.2)
      | some h =>
        (stepPortMap g loc ops sep h.index).point (entryVertex (ops.get h.index) h.port) := by
  let P := patchProgram g loc ops
  let t := mappedSlot loc (ops.get k) i
  have mem : (⟨k, i⟩ : SlotHit ops) ∈ slotHits loc ops t :=
    (slotHits_mem_iff loc ops sep t ⟨k, i⟩).mpr rfl
  obtain ⟨before, after, hSplit⟩ := List.append_of_mem mem
  have sorted := slotHits_indices_sorted loc ops t
  rw [hSplit] at sorted
  have hEarlier : (slotHits loc ops t).filter (fun h => decide (h.index.val < k.val)) = before := by
    rw [hSplit]
    exact filter_lt_of_sorted_split (fun h => h.index.val) before ⟨k, i⟩ after sorted
  -- Read the edge leaving `hitAttachment ⟨k, i⟩` from `program_slot_chain`.
  let f := hitAttachment g loc ops sep
  have revSplit :
      (slotAttachments g loc ops sep t).reverse =
        (after.map f).reverse ++ f ⟨k, i⟩ :: (before.map f).reverse := by
    rw [slotAttachments, hSplit, List.map_append, List.map_cons, List.reverse_append,
      List.reverse_cons, List.append_assoc]
    rfl
  have segMem :
      ((f ⟨k, i⟩).exit, slotChainTarget (before.map f).reverse (P.original (g.dest t.1 t.2))) ∈
      slotChain (P.original t.1, t.2) (slotAttachments g loc ops sep t).reverse
        (P.original (g.dest t.1 t.2)) := by
    rw [revSplit, slotChain_split]
    exact List.mem_append_right _ (slotChain_head_mem _ _ _)
  have chainEdge := program_slot_chain g loc ops sep t _ segMem
  have exitEdge := stepPortMap_internal_dest g loc ops sep k
    (exitSlot_internal (ops.get k) i) (exitSlot (ops.get k) i).2
  rw [exitSlot_dest (ops.get k) i] at exitEdge
  have mainEq :
      (stepPortMap g loc ops sep k).point ((templateExpansion (ops.get k)).original (dstStub i)) =
        slotChainTarget (before.map f).reverse (P.original (g.dest t.1 t.2)) :=
    exitEdge.symm.trans chainEdge
  dsimp only
  rw [hEarlier, mainEq]
  have hLast : (before.map f).reverse.head? = before.getLast?.map f := by
    rw [← List.map_reverse, List.head?_map, reverse_head_eq_getLast?]
  cases hr : (before.map f).reverse with
  | nil =>
    rw [hr] at hLast
    cases hl : before.getLast? with
    | none => rfl
    | some h => rw [hl] at hLast; cases hLast
  | cons p ps =>
    rw [hr] at hLast
    cases hl : before.getLast? with
    | none => rw [hl] at hLast; cases hLast
    | some h =>
      rw [hl] at hLast
      have hp : p = f h := Option.some.inj hLast
      rw [hp]; rfl

/-- Equivalent statement directly on `P.graph.dest` at the gadget's exit slot. -/
theorem stepPortMap_exit_dest [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    (k : Fin ops.length) (i : Fin (slotCount (ops.get k) + 1)) :
    let P := patchProgram g loc ops
    let t := mappedSlot loc (ops.get k) i
    let earlier := (slotHits loc ops t).filter (fun h => decide (h.index.val < k.val))
    P.graph.dest
      ((stepPortMap g loc ops sep k).point (exitSlot (ops.get k) i).1)
      (exitSlot (ops.get k) i).2 =
      match earlier.getLast? with
      | none => P.original (g.dest t.1 t.2)
      | some h =>
        (stepPortMap g loc ops sep h.index).point (entryVertex (ops.get h.index) h.port) := by
  have h := stepPortMap_internal_dest g loc ops sep k
    (exitSlot_internal (ops.get k) i) (exitSlot (ops.get k) i).2
  rw [exitSlot_dest (ops.get k) i] at h
  exact h.trans (stepPortMap_dstStub g loc ops sep k i)

end DiceReduction.Plesnik.PortGraphs
