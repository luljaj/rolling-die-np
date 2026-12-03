import DiceReduction.GraphRibbon
import DiceSwitch.Wiring

/-! The choice-independent five-contact diagram. A candidate has two
ordered fingers touching its target's two disks, in either order.
Root and finger contacts do not depend on the selected outgoing arcs.
The mark per disk handles empty disks and just subdivides a boundary
connection on a nonempty disk. -/
namespace DiceReduction.Graph

structure Options (n : Nat) where
  arity : Fin n → Nat
  dest : (i : Fin n) → Fin (arity i) → Fin n
  mainSlot : (i : Fin n) → Fin (arity i) → Bool

abbrev Setting {n} (O : Options n) := (i : Fin n) → Fin (O.arity i)
def selected {n O} (s : @Setting n O) : Choice n := fun i => O.dest i (s i)

inductive Contact {n} (O : Options n) where
  | mark (d : Vertex n)
  | root (i : Fin n)
  | finger (i : Fin n) (which : Fin (O.arity i)) (slot : Bool)
deriving DecidableEq

def disk {n O} : @Contact n O → Vertex n
  | .mark d => d
  | .root i => .main i.castSucc
  | .finger i w slot =>
    if slot = O.mainSlot i w then .main (O.dest i w).succ else .proxy (O.dest i w)

def star {n O} (s : @Setting n O) : Contact O → Contact O
  | .mark d => .mark d
  | .root i => .finger i (s i) false
  | .finger i w slot =>
    if w = s i then (if slot then .root i else .finger i w true) else .finger i w slot

@[simp] theorem star_three {n O} (s : @Setting n O) (c : Contact O) :
    star s (star s (star s c)) = c := by
  cases c with
  | mark => rfl
  | root i => simp [star]
  | finger i w slot => by_cases hw : w = s i <;> cases slot <;> simp [star,hw]

/-- One choice-independent clockwise successor around each disk. -/
structure DiskOrder {n} (O : Options n) where
  next : Contact O → Contact O
  inj : ∀ a b, next a = next b → a = b
  home : ∀ a, disk (next a) = disk a
  cycles : ∀ a b, disk a = disk b → ∃ k, steps next k a = b

def contour {n O} (r : @DiskOrder n O) (s : Setting O) (c : Contact O) :=
  r.next (star s c)

def OneContactOutline {n O} (r : @DiskOrder n O) (s : Setting O) :=
  ∀ c : Contact O, ∃ k, steps (contour r s) k (.mark (.main 0)) = c

def allContacts {n} (O : Options n) : List (Contact O) :=
  (vertices n).map Contact.mark ++ (List.finRange n).flatMap fun i =>
    .root i :: (List.finRange (O.arity i)).flatMap fun w => [.finger i w false,.finger i w true]

theorem contact_mem {n O} (c : @Contact n O) : c ∈ allContacts O := by
  have finMem {k} (v : Fin k) : v ∈ List.finRange k := List.mem_ofFn.mpr ⟨v,rfl⟩
  cases c with
  | mark v =>
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨v,?_,rfl⟩
    cases v with
    | main i => simp [vertices,finMem]
    | proxy i => simp [vertices,finMem]
  | root i => exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,finMem i,by simp⟩)
  | finger i w b =>
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨i,finMem i,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨w,finMem w,?_⟩)⟩
    cases b <;> simp

private theorem contour_returns {n O} (r : @DiskOrder n O) (s : Setting O) (c : Contact O) :
    ∃ k, steps (contour r s) (k+1) c = c := by
  apply permutation_returns (allContacts O) contact_mem _ _ c
  intro a b h
  simpa using congrArg (fun d => star s (star s d)) (r.inj _ _ h)

private def slotEdge {n O} (s : @Setting n O) (i : Fin n) (b : Bool) : Edge n :=
  if b = O.mainSlot i (s i) then .toMain i else .toProxy i

private theorem paired_tail {n O} (s : @Setting n O) (i : Fin n) (b : Bool) :
    home (selected s) (.dart (slotEdge s i b) true) = disk (.root i : Contact O) := by
  unfold slotEdge; split <;> rfl

private theorem paired_head {n O} (s : @Setting n O) (i : Fin n) (b : Bool) :
    home (selected s) (.dart (slotEdge s i b) false) = disk (.finger i (s i) b) := by
  by_cases h : b = O.mainSlot i (s i) <;> simp [slotEdge, disk, home, head, selected, h]

private theorem slots_unique {n O} (s : @Setting n O) {i j : Fin n} {b c : Bool}
    (h : slotEdge s i b = slotEdge s j c) : i = j ∧ b = c := by
  have tails := congrArg tail h
  have tid (u d) : tail (slotEdge s u d) = u := by unfold slotEdge; split <;> rfl
  rw [tid,tid] at tails
  subst j
  refine ⟨rfl,?_⟩
  cases hb : O.mainSlot i (s i) <;> cases b <;> cases c <;> simp_all [slotEdge]

private theorem directed_cut {n O} (r : @DiskOrder n O) (s : Setting O)
    (tree : Tree (selected s)) (i : Fin n) (b : Bool) :
    ∃ k, steps (contour r s) k
      (if b then .finger i (s i) false else .root i) = .finger i (s i) b := by
  let before : Contact O := if b then .finger i (s i) false else .root i
  let target : Contact O := .finger i (s i) b
  let g := contour r s
  obtain ⟨side,hroot,hfinger,others⟩ := tree_cuts tree (slotEdge s i b)
  rw [paired_tail] at hroot
  rw [paired_head] at hfinger
  have same (j : Fin n) (q : Bool) (diff : ¬(j = i ∧ q = b)) :
      side (disk (.root j : Contact O)) = side (disk (.finger j (s j) q)) := by
    have hh := others (slotEdge s j q) (fun he => diff (slots_unique s he))
    simpa only [paired_head,paired_tail] using hh
  have old : side (disk before) = false := by
    cases b with
    | false => exact hroot
    | true => exact (same i false (by simp)).symm.trans hroot
  have forward : star s before = target := by cases b <;> simp [before,target,star]
  apply Classical.byContradiction
  intro never
  have stays (p : Contact O) (seen : ∃ k, steps g k before = p)
      (inside : side (disk p) = true) : side (disk (g p)) = true := by
    change side (disk (r.next (star s p))) = true
    rw [r.home]
    cases p with
    | mark => exact inside
    | root j =>
      have neq : j ≠ i := fun e => Bool.noConfusion (hroot.symm.trans (e ▸ inside))
      exact (same j false (fun e => neq e.1)).symm.trans inside
    | finger j w q =>
      by_cases hw : w = s j
      · subst w
        have diff : ¬(j = i ∧ q = b) := by
          rintro ⟨rfl,rfl⟩; exact never seen
        have fromRoot := (same j q diff).trans inside
        have neq : j ≠ i := fun e => Bool.noConfusion (hroot.symm.trans (e ▸ fromRoot))
        cases q with
        | true => simpa [star] using fromRoot
        | false => simpa [star] using (same j true (fun e => neq e.1)).symm.trans fromRoot
      · simpa [star,hw] using inside
  have trapped (k : Nat) : side (disk (steps g (k+1) before)) = true := by
    induction k with
    | zero =>
      change side (disk (r.next (star s before))) = true
      rw [r.home,forward]; exact hfinger
    | succ k ih => exact stays _ ⟨_,rfl⟩ ih
  obtain ⟨k,ret⟩ := contour_returns r s before
  change steps g (k+1) before = before at ret
  exact Bool.noConfusion (old.symm.trans (ret ▸ trapped k))

/-- Directed reachability following the actual contour permutation. -/
def Along {n O} (r : @DiskOrder n O) (s : Setting O) (a b : Contact O) : Prop :=
  ∃ k, steps (contour r s) k a = b

theorem along_trans {n O r s a b c} (h : @Along n O r s a b)
    (g : Along r s b c) : Along r s a c := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  exact ⟨i+j,by rw [steps_add,hi,hj]⟩

theorem along_symm {n O r s a b} (h : @Along n O r s a b) :
    Along r s b a := by
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨j,hj⟩ := contour_returns r s (steps (contour r s) k a)
    apply along_trans (b := steps (contour r s) k a) _ ih
    exact ⟨j,by simpa only [steps,steps_comm] using hj⟩

private theorem root_to_finger {n O} (r : @DiskOrder n O) (s : Setting O)
    (tree : Tree (selected s)) (i : Fin n) (q : Bool) :
    Along r s (.root i) (.finger i (s i) q) := by
  have first := directed_cut r s tree i false
  cases q with
  | false => exact first
  | true => exact along_trans first (directed_cut r s tree i true)

private theorem star_along {n O} (r : @DiskOrder n O) (s : Setting O)
    (tree : Tree (selected s)) (c : Contact O) : Along r s c (star s c) := by
  cases c with
  | mark => exact ⟨0,rfl⟩
  | root i => exact root_to_finger r s tree i false
  | finger i w q =>
    by_cases h : w = s i
    · subst w
      cases q with
      | false => simpa [star] using directed_cut r s tree i true
      | true => simpa [star] using along_symm (root_to_finger r s tree i true)
    · exact ⟨0,by simp [steps,star,h]⟩

private theorem disk_along {n O} (r : @DiskOrder n O) (s : Setting O)
    (tree : Tree (selected s)) {a b} (same : disk a = disk b) : Along r s a b := by
  have rotation (c : Contact O) : Along r s c (r.next c) := by
    have two := along_trans (star_along r s tree c) (star_along r s tree (star s c))
    exact along_trans two ⟨1,by simp [steps,contour]⟩
  obtain ⟨k,hk⟩ := r.cycles a b same
  subst b
  clear same
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih => exact along_trans ih (rotation _)

private theorem root_finger_reach {n O} (s : @Setting n O) (i : Fin n) (b : Bool) :
    Reach (selected s) (disk (.root i : Contact O)) ↔
    Reach (selected s) (disk (.finger i (s i) b)) := by
  by_cases main : b = O.mainSlot i (s i)
  · simp [disk,main]; exact ⟨fun h => .step h (.forward i), fun h => .step h (.backward i)⟩
  · simp [disk,main]; exact ⟨fun h => .step h (.leafward i), fun h => .step h (.leafback i)⟩

private theorem star_preserves_component {n O} (s : @Setting n O) (c : Contact O)
    (h : Reach (selected s) (disk c)) : Reach (selected s) (disk (star s c)) := by
  cases c with
  | mark => exact h
  | root i => exact (root_finger_reach s i false).mp h
  | finger i w q =>
    by_cases eqv : w = s i
    · subst w; have atRoot := (root_finger_reach s i q).mpr h
      cases q with
      | false => simpa [star] using (root_finger_reach s i true).mp atRoot
      | true => simpa [star] using atRoot
    · simpa [star,eqv] using h

private theorem selected_destinations {n O} (s : @Setting n O) (i : Fin n) :
    disk (.finger i (s i) (O.mainSlot i (s i))) = .main ((selected s) i).succ ∧
    disk (.finger i (s i) (!(O.mainSlot i (s i)))) = .proxy ((selected s) i) := by
  simp [disk,selected]

/-- One circuit in the choice-independent exterior wiring iff the source
choices form a Hamiltonian path. This holds for every local cyclic order at
the disks and for either finger order in every candidate pair. -/
theorem contact_outline_iff_tree {n O} (r : @DiskOrder n O) (s : Setting O) :
    OneContactOutline r s ↔ Tree (selected s) := by
  constructor
  · intro one
    refine ⟨?_,edge_count _⟩
    intro v
    obtain ⟨k,hk⟩ := one (.mark v)
    have reaches (k : Nat) :
        Reach (selected s) (disk (steps (contour r s) k (.mark (.main 0)))) := by
      induction k with
      | zero => exact .root
      | succ k ih =>
        change Reach _ (disk (r.next (star s _)))
        rw [r.home]
        exact star_preserves_component _ _ ih
    have hv := reaches k
    rwa [hk] at hv
  · intro tree
    have join (i : Fin n) (b : Bool) :
        Along r s (.mark (disk (.root i : Contact O))) (.mark (disk (.finger i (s i) b))) :=
      along_trans (disk_along r s tree (b := .root i) rfl)
        (along_trans (root_to_finger r s tree i b) (disk_along r s tree rfl))
    have marks {v} (reach : Reach (selected s) v) :
        Along r s (.mark (.main 0)) (.mark v) := by
      induction reach with
      | root => exact ⟨0,rfl⟩
      | step _ adj ih =>
        cases adj with
        | forward i => exact along_trans ih ((selected_destinations s i).1 ▸ join i _)
        | backward i => exact along_trans ih (along_symm ((selected_destinations s i).1 ▸ join i _))
        | leafward i => exact along_trans ih ((selected_destinations s i).2 ▸ join i _)
        | leafback i => exact along_trans ih (along_symm ((selected_destinations s i).2 ▸ join i _))
    intro c
    exact along_trans (marks (tree.1 (disk c))) (disk_along r s tree rfl)

/-- Read the black sector after logical even pin 2k. Enter the odd pin
2k+1, apply the certified physical matching (identified using the reflected
logical-to-physical labelling), then read its even exit. -/
def logicalBlackStep (right : Bool) (k : Fin 5) : Option Nat := do
  let physical := (10 - (2*k.val+1)) % 10
  let mate? ← (if right then DiceSwitch.rightExits else DiceSwitch.leftExits)[physical]?
  let mate ← mate?
  return ((10-mate.val)%10)/2

def fiveStar (right : Bool) (i : Fin 5) : Nat :=
  if right then
    match i.val with | 0 => 3 | 3 => 4 | 4 => 0 | z => z
  else
    match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | z => z

/-- Rotation of the black intervals agrees exactly with the five-contact
star and its two fixed inactive intervals, in both achievable physical modes. -/
theorem physical_black_sectors :
    ∀ b k, logicalBlackStep b k = some (fiveStar b k) := by decide

/-- The listed targets at each tail are exactly its available arcs. -/
def ListsArcs {n} (O : Options n) (D : Main n → Main n → Prop) : Prop :=
  ∀ i j, D i.castSucc j.succ ↔ ∃ w, O.dest i w = j

theorem allowed_settings {n} {O : Options n} {D} (listed : ListsArcs O D) :
    (∃ f, Allowed D f ∧ Tree f) ↔ ∃ s : Setting O, Tree (selected s) := by
  constructor
  · rintro ⟨f,allow,tree⟩
    have atTail (i) := (listed i (f i)).mp (allow i)
    let s : Setting O := fun i => Classical.choose (atTail i)
    have hsel : selected s = f := funext (fun i => Classical.choose_spec (atTail i))
    exact ⟨s,hsel ▸ tree⟩
  · rintro ⟨s,tree⟩
    exact ⟨selected s,fun i => (listed i _).mpr ⟨s i,rfl⟩,tree⟩

/-- From an unselected source graph to the same exterior contact diagram
for all settings. No candidate choice is used to specify its disk order. -/
theorem source_cycle_iff_contact_outline {n} (D : Main n → Main n → Prop)
    (O : Options (2*n+1)) (listed : ListsArcs O (numberedCut D)) (r : DiskOrder O) :
    HamiltonianCycle D 0 ↔ ∃ s : Setting O, OneContactOutline r s := by
  rw [source_cycle_iff_proxy_tree,allowed_settings listed]
  simp only [contact_outline_iff_tree]

/-- Each black contact interval has two pins. Internal paths take its odd
pin to the even pin at the next interval in the local star; exterior wires
take the even pin to the odd pin of the next interval on the disk. -/
inductive Pin {n} (O : Options n) where
  | odd (c : Contact O)
  | even (c : Contact O)
deriving DecidableEq

inductive Wired {n O} (r : @DiskOrder n O) (s : Setting O) : Pin O → Pin O → Prop where
  | inside (c) : Wired r s (.odd c) (.even (star s c))
  | insideRev (c) : Wired r s (.even (star s c)) (.odd c)
  | outside (c) : Wired r s (.even c) (.odd (r.next c))
  | outsideRev (c) : Wired r s (.odd (r.next c)) (.even c)

inductive WiredReach {n O} (r : @DiskOrder n O) (s : Setting O) : Pin O → Prop where
  | base : WiredReach r s (.odd (.mark (.main 0)))
  | step : WiredReach r s a → Wired r s a b → WiredReach r s b

private def sector {n O} (s : @Setting n O) : Pin O → Contact O
  | .odd c => c
  | .even c => star s (star s c)

private theorem wire_along {n O r s a b} (h : @Wired n O r s a b) :
    Along r s (sector s a) (sector s b) := by
  cases h with
  | inside c => exact ⟨0,by simp [steps,sector]⟩
  | insideRev c => exact ⟨0,by simp [steps,sector]⟩
  | outside c => exact ⟨1,by simp [steps,sector,contour]⟩
  | outsideRev c => exact along_symm ⟨1,by simp [steps,sector,contour]⟩

theorem all_pins_iff_outline {n O} (r : @DiskOrder n O) (s : Setting O) :
    (∀ p, WiredReach r s p) ↔ OneContactOutline r s := by
  constructor
  · intro wires c
    have reachable {p} (h : WiredReach r s p) :
        Along r s (.mark (.main 0)) (sector s p) := by
      induction h with
      | base => exact ⟨0,rfl⟩
      | step _ edge ih => exact along_trans ih (wire_along edge)
    exact reachable (wires (.odd c))
  · intro circuit
    have odd (c : Contact O) : WiredReach r s (.odd c) := by
      obtain ⟨k,rfl⟩ := circuit c
      induction k with
      | zero => exact .base
      | succ k ih => exact .step (.step ih (.inside _)) (.outside _)
    intro p
    cases p with
    | odd c => exact odd c
    | even c =>
      have h := WiredReach.step (odd (star s (star s c))) (Wired.inside _)
      simpa only [star_three] using h

theorem source_cycle_iff_wired_pins {n} (D : Main n → Main n → Prop)
    (O : Options (2*n+1)) (listed : ListsArcs O (numberedCut D)) (r : DiskOrder O) :
    HamiltonianCycle D 0 ↔ ∃ s : Setting O, ∀ p, WiredReach r s p := by
  rw [source_cycle_iff_contact_outline D O listed r]
  simp only [all_pins_iff_outline]

def fiveContacts {n O} (i : Fin n) (w₀ w₁ : Fin (O.arity i)) (k : Nat) : Contact O :=
  match k with
  | 0 => .root i
  | 1 => .finger i w₀ false
  | 2 => .finger i w₀ true
  | 3 => .finger i w₁ false
  | _ => .finger i w₁ true

/-- A local identification with the actual contact records at a binary tail.
Reading the real switch's physical exit at each odd logical pin has exactly
the same effect as the star used by the global pin theorem. -/
theorem physical_step_is_star {n O} (s : @Setting n O) (i : Fin n)
    (w₀ w₁ : Fin (O.arity i)) (distinct : w₀ ≠ w₁) (right : Bool)
    (choice : s i = if right then w₁ else w₀) (k : Fin 5) :
    (logicalBlackStep right k).map (fiveContacts i w₀ w₁) =
      some (star s (fiveContacts i w₀ w₁ k.val)) := by
  have possibilities : ∀ j : Fin 5, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide
  rw [physical_black_sectors]
  rcases possibilities k with rfl|rfl|rfl|rfl|rfl <;> cases right <;>
    simp_all [fiveStar,fiveContacts,star,Ne.symm distinct]

end DiceReduction.Graph