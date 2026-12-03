import DiceReduction.PlaneFaces

namespace DiceReduction.Plane
open Strip StrandCounts

inductive Marked (A : Type) where
  | put (b : Disk A) (turns i : Nat)
  | tie (x y : A) (i : Nat)

def Marked.erase {A} : Marked A → Macro
  | .put b q i => .box b.id b.kind q i
  | .tie _ _ i => .join i

/-- The setting is looked up by source disk when encountering its switch. -/
def realStep (setting : Nat → Bool) : Macro → Op
  | .box id kind q i => run (setting id) ((rotateBox q kind).map (liftEvent i))
  | .join i => atLane i cap

def realRun (setting : Nat → Bool) (cmds : List Macro) (f : State) : State :=
  cmds.foldl (fun g cmd => realStep setting cmd g) f

def paint {A} [DecidableEq A] (c : A → Bool) (x y : A) (b : Bool) : A → Bool :=
  fun z => if z=x ∨ z=y then b else c z

def admits {A} (setting : Nat → Bool) (b : Disk A) (c : A → Bool) : Bool :=
  acceptsBox b.kind (setting b.id) (b.pins.map c)

/-- Direct symbolic coloring interpretation: a disk checks its local
matching; a joined exterior pair ranges over its two possible colors. -/
def labelStep {A} [DecidableEq A] (setting : Nat → Bool) (u : Marked A)
    (f : (A → Bool) → Nat) (c : A → Bool) : Nat := match u with
  | .put d _ _ => if admits setting d c then f c else 0
  | .tie x y _ => f (paint c x y false) + f (paint c x y true)

def labelRun {A} [DecidableEq A] (setting : Nat → Bool) (cmds : List (Marked A))
    (f : (A → Bool) → Nat) : (A → Bool) → Nat :=
  cmds.foldl (fun g u => labelStep setting u g) f

/-- Each step's named pins agree with the physical lane action. -/
inductive Aligned {A : Type} : List A → List (Marked A) → List A → Prop where
  | done (xs) : Aligned xs [] xs
  | put {p xs s} (b : Disk A) (q)
      (size : xs.length = arity b.kind)
      (relabel : ∀ c, rotateColors q (xs.map c) = b.pins.map c)
      {more final} : Aligned (p++xs++s) more final →
      Aligned (p++s) (.put b q p.length :: more) final
  | tie {p x y s more final} :
      (p++x::y::s).Nodup → Aligned (p++s) more final →
      Aligned (p++x::y::s) (.tie x y p.length :: more) final

theorem Aligned.append {A xs u mid v final} (a : @Aligned A xs u mid) (b : Aligned mid v final) :
    Aligned xs (u++v) final := by
  induction a with
  | done => exact b
  | put d q h r _ ih => exact .put d q h r (ih b)
  | tie nd _ ih => exact .tie nd (ih b)

private theorem paint_words {A} [DecidableEq A] {p : List A} {x y s}
    (distinct : (p++x::y::s).Nodup) (c : A → Bool) (b : Bool) :
    (p++x::y::s).map (paint c x y b) = p.map c ++ b::b::s.map c := by
  have parts := List.pairwise_append.mp distinct
  have suffix := List.nodup_cons.mp parts.2.1
  have after := List.nodup_cons.mp suffix.2
  have prefixEq : p.map (paint c x y b) = p.map c := by
    apply List.map_congr_left
    intro z hz
    have dx : z ≠ x := parts.2.2 z hz x (by simp)
    have dy : z ≠ y := parts.2.2 z hz y (by simp)
    simp [paint,dx,dy]
  have suffixEq : s.map (paint c x y b) = s.map c := by
    apply List.map_congr_left
    intro z hz
    have dx : z ≠ x := fun he => suffix.1 (List.mem_cons_of_mem _ (he ▸ hz))
    have dy : z ≠ y := fun he => after.1 (he ▸ hz)
    simp [paint,dx,dy]
  simp [prefixEq,suffixEq,paint]

theorem labeled_semantics {A} [DecidableEq A] {xs cmds final}
    (cert : @Aligned A xs cmds final) (setting : Nat → Bool)
    (f : State) (symbol : (A → Bool) → Nat)
    (input : ∀ c, f (xs.map c) = symbol c) (c : A → Bool) :
    realRun setting (cmds.map Marked.erase) f (final.map c) =
      labelRun setting cmds symbol c := by
  induction cert generalizing f symbol with
  | done => exact input _
  | @put p sub s b q size rel more final first ih =>
    apply ih
    intro c
    change run _ _ f ((p++sub++s).map c) = _
    have inserted := rotated_inserts b.kind (setting b.id) q (p.map c) (sub.map c) (s.map c) f
      (by simpa using size)
    simpa [List.append_assoc,rel c,labelStep,admits,← input c] using inserted
  | @tie p x y s more final distinct second ih =>
    apply ih
    intro colors
    change atLane p.length cap f ((p++s).map colors) = _
    have capAt := at_prefix (p.map colors) cap f (s.map colors)
    rw [List.length_map] at capAt
    rw [List.map_append,capAt]
    simp only [cap,labelStep]
    rw [← input (paint colors x y false),← input (paint colors x y true),
      paint_words distinct,paint_words distinct]

private theorem rotate_suffix (left rest : List Bool) :
    rotateColors left.length (rest++left) = left++rest := by
  obtain emp | ⟨previous,b,he⟩ := left.eq_nil_or_concat
  · subst left; simp [rotateColors]
  · have shorter : previous.length < left.length := by simp [he]
    subst left
    simp only [List.concat_eq_append]
    have ih := rotate_suffix previous (b::rest)
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    rw [show rest ++ (previous++[b]) = (rest++previous)++[b] by simp]
    simp only [rotateColors,rotate_concat]
    simpa only [List.append_assoc,List.singleton_append,List.cons_append] using ih
termination_by left.length

def diskList {A} : List (Marked A) → List (Disk A)
  | [] => []
  | .put b _ _ :: more => b::diskList more
  | .tie _ _ _ :: more => diskList more

def wireList {A} : List (Marked A) → List (A × A)
  | [] => []
  | .put _ _ _ :: more => wireList more
  | .tie x y _ :: more => (x,y)::wireList more

def wirePins {A} (edges : List (A × A)) : List A := edges.flatMap fun e => [e.1,e.2]

/-- Every byte of a disk's local test depends only on its incident pins.
A previously joined pair is therefore immaterial to a later disk. -/
def Fresh {A} : List (Marked A) → Prop
  | [] => True
  | .put _ _ _ :: more => Fresh more
  | .tie x y _ :: more => (∀ d ∈ diskList more, x ∉ d.pins ∧ y ∉ d.pins) ∧ Fresh more

structure AssemblyRecord {A} (m : A → A) (xs : List A) (todo : List (Disk A))
    (cmds : List (Marked A)) (final : List A) : Prop where
  disks : (diskList cmds).Perm todo
  partition : (allEnds xs todo).Perm (final ++ wirePins (wireList cmds))
  mates : ∀ e ∈ wireList cmds, m e.1 = e.2
  fresh : Fresh cmds

theorem splices_aligned {A} [DecidableEq A] {m : A → A} {xs todo cmds final}
    (h : Splices m xs todo cmds final) (unique : (allEnds xs todo).Nodup) :
    ∃ marked, marked.map Marked.erase = cmds ∧ Aligned xs marked final ∧ AssemblyRecord m xs todo marked final := by
  induction h with
  | finish xs => exact ⟨[],rfl,.done _,.refl _,by simp [allEnds,wirePins,wireList],by simp [wireList],True.intro⟩
  | @attach p u s dp b ds left right more final atDisk tail ih =>
    let inserted := m u::(right++left)
    let prestep := p++u::inserted++s
    let pending := (dp++ds).flatMap Disk.pins
    have reorder : (allEnds (p++u::s) (dp++b::ds)).Perm (prestep++pending) := by
      apply List.perm_iff_count.mpr; intro z
      simp [allEnds,prestep,inserted,pending,atDisk,List.count_cons]; omega
    have nd := reorder.nodup unique
    have first := (List.pairwise_append.mp nd).1
    have removed : (allEnds (p++(right++left)++s) (dp++ds)).Sublist (prestep++pending) := by
      simp [allEnds,prestep,pending,inserted,List.append_assoc]
    obtain ⟨marks,me,aligned,rec⟩ := ih (nd.sublist removed)
    refine ⟨.put b left.length (p.length+1) :: .tie u (m u) p.length :: marks,?_,?_,?_⟩
    · simp [Marked.erase,me]
    · have put := @Aligned.put A (p++[u]) inserted s b left.length
          (by have hb := b.size; rw [atDisk] at hb; simp [inserted] at hb ⊢; omega)
          (fun c => by
            have hrot := rotate_suffix (left.map c) ((m u::right).map c)
            simpa [inserted,atDisk,List.append_assoc] using hrot)
          (.tie u (m u) p.length :: marks) final
      have join := Aligned.tie (p := p) (x := u) (y := m u) (s := (right++left)++s)
        (by simpa [prestep,inserted,List.append_assoc] using first)
        (by simpa [List.append_assoc] using aligned)
      simpa [List.append_assoc] using put (by simpa [inserted,List.append_assoc] using join)

    · classical
      constructor
      · change (b::diskList marks).Perm (dp++b::ds)
        exact (rec.disks.cons b).trans (List.perm_middle.symm)
      · have reorder2 : (allEnds (p++u::s) (dp++b::ds)).Perm
            (u::m u::allEnds (p++(right++left)++s) (dp++ds)) := by
          apply List.perm_iff_count.mpr; intro k
          simp [allEnds,atDisk,List.count_cons]; omega
        apply reorder2.trans
        apply ((rec.partition.cons (m u)).cons u).trans
        apply List.perm_iff_count.mpr; intro k
        simp [wirePins,wireList,List.count_cons]; omega
      · intro e present
        rcases List.mem_cons.mp present with eqv|hm
        · subst e; rfl
        · exact rec.mates e hm
      · refine ⟨?_,rec.fresh⟩
        intro d hd
        have has := rec.disks.mem_iff.mp hd
        have outside (z) (hz : z ∈ d.pins) : z ∈ pending := List.mem_flatMap.mpr ⟨d,has,hz⟩
        have apart := (List.pairwise_append.mp nd).2.2
        have uIn : u ∈ prestep := by simp [prestep]
        have vIn : m u ∈ prestep := by simp [prestep,inserted]
        exact ⟨fun h => apart _ uIn _ (outside _ h) rfl,fun h => apart _ vIn _ (outside _ h) rfl⟩

end DiceReduction.Plane