import DiceReduction.GraphNormalization

/-! Rotation-system boundaries of the actual paired-edge multigraph.
Each vertex receives a mark in its boundary cycle, including isolated
vertices. Every edge supplies two darts. A boundary step crosses a band
and takes the next incidence in the cyclic order of the destination disk.
-/
namespace DiceReduction.Graph

inductive Flag (n : Nat) where
  | mark (v : Vertex n)
  | dart (e : Edge n) (atTail : Bool)
deriving DecidableEq

def tail {n} : Edge n → Fin n
  | .toMain i | .toProxy i => i

def head {n} (f : Choice n) : Edge n → Vertex n
  | .toMain i => .main (f i).succ
  | .toProxy i => .proxy (f i)

def home {n} (f : Choice n) : Flag n → Vertex n
  | .mark v => v
  | .dart e true => .main (tail e).castSucc
  | .dart e false => head f e

def flip {n} : Flag n → Flag n
  | .mark v => .mark v
  | .dart e dir => .dart e (!dir)

@[simp] theorem flip_twice {n} (p : Flag n) : flip (flip p) = p := by
  cases p with | mark => rfl | dart e b => cases b <;> rfl

/-- Natural iteration, with zero meaning no steps. -/
def steps {A : Type} (g : A → A) : Nat → A → A
  | 0,x => x
  | k+1,x => g (steps g k x)

theorem steps_add {A} (g : A → A) (k l : Nat) (x : A) :
    steps g (k+l) x = steps g l (steps g k x) := by
  induction l with
  | zero => rfl
  | succ l ih => change g (steps g (k+l) x) = _; rw [ih]; rfl

theorem steps_comm {A} (g : A → A) (k : Nat) (x : A) :
    steps g k (g x) = g (steps g k x) := by
  induction k with
  | zero => rfl
  | succ _ ih => exact congrArg g ih

/-- These are the usual local rotation-system conditions. The successor
is injective, preserves the incident vertex and cycles around that vertex. -/
structure Rotation {n} (f : Choice n) where
  next : Flag n → Flag n
  injective : ∀ x y, next x = next y → x = y
  atVertex : ∀ x, home f (next x) = home f x
  cyclic : ∀ x y, home f x = home f y → ∃ k, steps next k x = y

def outlineNext {n f} (r : @Rotation n f) (p : Flag n) : Flag n := r.next (flip p)

/-- One orbit of the actual boundary permutation. The root mark also handles
the single-vertex, no-edge case. -/
def OneOutline {n f} (r : @Rotation n f) : Prop :=
  ∀ p, ∃ k, steps (outlineNext r) k (.mark (.main 0)) = p

theorem finite_bound {A} [DecidableEq A] {xs ys : List A} (nd : xs.Nodup)
    (inc : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ha := inc a (by simp)
    have hh := List.nodup_cons.mp nd
    have sub : ∀ b ∈ xs, b ∈ ys.erase a := by
      intro b hb
      have ne : b ≠ a := fun e => hh.1 (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (inc b (by simp [hb]))
    have le := ih hh.2 sub
    rw [List.length_erase_of_mem ha] at le
    have pos := List.length_pos_of_mem ha
    simp; omega

theorem permutation_returns {A} [DecidableEq A] (all : List A) (cover : ∀ x, x ∈ all)
    (g : A → A) (inj : ∀ x y, g x = g y → x = y) (a : A) :
    ∃ k, steps g (k+1) a = a := by
  apply Classical.byContradiction
  intro never
  have distinct (i j : Nat) (h : i < j) : steps g i a ≠ steps g j a := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => omega
      | succ k => exact fun he => never ⟨k,he.symm⟩
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j => exact fun he => ih j (by omega) (inj _ _ he)
  let sample := List.ofFn (n := all.length+1) (fun i => steps g i.val a)
  have nd : sample.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [sample,List.getElem_ofFn] using distinct i j hij
  have impossible := finite_bound nd (fun x _ => cover x)
  simp only [sample,List.length_ofFn] at impossible
  omega

private def flags (n : Nat) : List (Flag n) :=
  (vertices n).map Flag.mark ++ (edges n).flatMap (fun e => [.dart e true,.dart e false])

private theorem all_flags {n} (p : Flag n) : p ∈ flags n := by
  have finMem {k} (v : Fin k) : v ∈ List.finRange k :=
    List.mem_ofFn.mpr ⟨v,rfl⟩
  have ev (e : Edge n) : e ∈ edges n := by
    cases e with
    | toMain i => simp [edges,finMem]
    | toProxy i => simp [edges,finMem]
  cases p with
  | mark v =>
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨v,?_,rfl⟩
    cases v with
    | main i => simp [vertices,finMem]
    | proxy i => simp [vertices,finMem]
  | dart e b =>
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨e,ev e,by cases b <;> simp⟩

private theorem face_returns {n f} (r : @Rotation n f) (p : Flag n) :
    ∃ k, steps (outlineNext r) (k+1) p = p := by
  apply permutation_returns (flags n) all_flags _ _ p
  intro a b h
  simpa using congrArg flip (r.injective _ _ h)

/-- For this edge, every other edge stays on one side and the marked
edge crosses from false at its tail to true at its head. -/
def Cuts {n} {f : Choice n} (e : Edge n) (side : Vertex n → Bool) : Prop :=
  side (home f (.dart e true)) = false ∧ side (home f (.dart e false)) = true ∧
    ∀ e' : Edge n, e' ≠ e → side (home f (.dart e' true)) = side (home f (.dart e' false))

theorem tree_cuts {n} {f : Choice n} (tree : Tree f) (e : Edge n) :
    ∃ side, @Cuts n f e side := by
  obtain ⟨rank,unique,step⟩ := tree_rank tree
  cases e with
  | toProxy i =>
    let side : Vertex n → Bool
      | .main _ => false
      | .proxy u => decide (u = f i)
    have inj : ∀ j k, f j = f k → j = k := by
      intro j k hj
      have e := congrArg (fun w : Fin n => rank w.succ) hj
      change rank (f j).succ = rank (f k).succ at e
      rw [step,step] at e
      have he := unique _ _ (Nat.add_right_cancel e)
      exact Fin.ext (congrArg (fun v : Main n => v.val) he)
    refine ⟨side,rfl,by simp [side,home,head],?_⟩
    intro e' distinct
    cases e' with
    | toMain j => rfl
    | toProxy j =>
      have neq : f j ≠ f i := fun eqv => distinct (congrArg Edge.toProxy (inj j i eqv))
      simp [home,head,side,neq]
  | toMain i =>
    let time : Vertex n → Nat
      | .main v => rank v
      | .proxy u => rank u.succ - 1
    let side := fun v => decide (rank i.castSucc < time v)
    refine ⟨side,by simp [side,time,home,tail],by simp [side,time,home,head,step],?_⟩
    intro e' distinct
    cases e' with
    | toMain j =>
      have neq : rank i.castSucc ≠ rank j.castSucc := by
        intro eqv
        have heq := unique _ _ eqv
        have ij : i = j := Fin.ext (congrArg (fun w : Main n => w.val) heq)
        exact distinct (congrArg Edge.toMain ij.symm)
      simp [side,time,home,head,tail,step]
      omega
    | toProxy j => simp [side,time,home,head,tail,step]

private theorem bridge_in_orbit {n f} (r : @Rotation n f) (e : Edge n)
    {side} (cut : @Cuts n f e side) :
    ∃ k, steps (outlineNext r) k (.dart e true) = .dart e false := by
  obtain ⟨outside,inside,elsewhere⟩ := cut
  apply Classical.byContradiction
  intro never
  let a := Flag.dart e true
  let b := Flag.dart e false
  let g := outlineNext r
  have stays (p : Flag n) (seen : ∃ k, steps g k a = p)
      (within : side (home f p) = true) : side (home f (g p)) = true := by
    change side (home f (r.next (flip p))) = true
    rw [r.atVertex]
    cases p with
    | mark v => exact within
    | dart e' dir =>
      by_cases eqv : e' = e
      · subst e'; cases dir with
        | false => exact False.elim (never seen)
        | true => simp [outside] at within
      · cases dir with
        | true => exact (elsewhere e' eqv).symm.trans within
        | false => exact (elsewhere e' eqv).trans within
  have trapped (k : Nat) : side (home f (steps g (k+1) a)) = true := by
    induction k with
    | zero => exact (congrArg side (r.atVertex (flip a))).trans inside
    | succ k ih => exact stays _ ⟨_,rfl⟩ ih
  obtain ⟨k,ret⟩ := face_returns r a
  have bad := trapped k
  change steps g (k+1) a = a at ret
  rw [ret] at bad
  exact Bool.noConfusion (outside.symm.trans bad)

private def InOrbit {n f} (r : @Rotation n f) (p : Flag n) : Prop :=
  ∃ k, steps (outlineNext r) k (.mark (.main 0)) = p

private theorem append_steps {n f} (r : @Rotation n f) {p q : Flag n}
    (h : InOrbit r p) (more : ∃ k, steps (outlineNext r) k p = q) : InOrbit r q := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := more
  exact ⟨i+j,by rw [steps_add,hi,hj]⟩

private theorem reverse_steps {n f} (r : @Rotation n f) (p : Flag n) (k : Nat) :
    ∃ j, steps (outlineNext r) j (steps (outlineNext r) k p) = p := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := face_returns r (steps (outlineNext r) k p)
    obtain ⟨j,hj⟩ := ih
    refine ⟨i+j,?_⟩
    rw [steps_add]
    change steps _ j (steps _ i (outlineNext r (steps _ k p))) = p
    rw [steps_comm]
    exact (congrArg (steps (outlineNext r) j) hi).trans hj

private theorem flip_in_orbit {n f} (r : @Rotation n f) (tree : Tree f)
    (p : Flag n) (h : InOrbit r p) : InOrbit r (flip p) := by
  cases p with
  | mark v => exact h
  | dart e dir =>
    obtain ⟨_,cut⟩ := tree_cuts tree e
    obtain ⟨k,forward⟩ := bridge_in_orbit r e cut
    cases dir with
    | true => exact append_steps r h ⟨k,forward⟩
    | false =>
      have rev := reverse_steps r (.dart e true) k
      rw [forward] at rev
      exact append_steps r h rev

private theorem around_orbit {n f} (r : @Rotation n f) (tree : Tree f)
    {p q} (h : InOrbit r p) (same : home f p = home f q) : InOrbit r q := by
  have nextClosed (d) (hd : InOrbit r d) : InOrbit r (r.next d) := by
    have jump := flip_in_orbit r tree d hd
    apply append_steps r jump
    exact ⟨1, by simp [steps,outlineNext]⟩
  obtain ⟨k,hk⟩ := r.cyclic p q same
  rw [← hk]
  clear hk
  induction k with
  | zero => exact h
  | succ k ih => exact nextClosed _ ih

/-- For any cyclic incidence orders, the boundary of the proxy graph has
one circuit iff the original choice gives a tree. No Euler characteristic or
planarity premise is needed for this equivalence. -/
theorem one_outline_iff_tree {n f} (r : @Rotation n f) : OneOutline r ↔ Tree f := by
  constructor
  · intro one
    refine ⟨?_,edge_count _⟩
    have move (d : Flag n) (h : Reach f (home f d)) : Reach f (home f (outlineNext r d)) := by
      change Reach f (home f (r.next (flip d)))
      rw [r.atVertex]
      cases d with
      | mark => exact h
      | dart e b =>
        cases e with
        | toMain i => cases b with
          | true => exact .step h (.forward i)
          | false => exact .step h (.backward i)
        | toProxy i => cases b with
          | true => exact .step h (.leafward i)
          | false => exact .step h (.leafback i)
    intro v
    obtain ⟨k,hk⟩ := one (.mark v)
    have reached : Reach f (home f (steps (outlineNext r) k (.mark (.main 0)))) := by
      clear hk
      induction k with
      | zero => exact .root
      | succ _ ih => exact move _ ih
    rwa [hk] at reached
  · intro tree
    have marks {v} (h : Reach f v) : InOrbit r (.mark v) := by
      induction h with
      | root => exact ⟨0,rfl⟩
      | step _ adj ih =>
        have across (e : Edge n) (dir : Bool) (h : InOrbit r (.mark (home f (.dart e dir)))) :
            InOrbit r (.mark (home f (flip (.dart e dir)))) :=
          around_orbit r tree (flip_in_orbit r tree _ (around_orbit r tree h (q := .dart e dir) rfl)) rfl
        cases adj with
        | forward i => exact across (.toMain i) true ih
        | backward i => exact across (.toMain i) false ih
        | leafward i => exact across (.toProxy i) true ih
        | leafback i => exact across (.toProxy i) false ih
    intro p
    exact around_orbit r tree (marks (tree.1 (home f p))) rfl

end DiceReduction.Graph