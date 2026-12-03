import DiceReduction.PlaneColorCount

namespace DiceReduction.Plane
open StrandCounts

/-- An entirely monochrome solution to the equality constraints means the
closed strand system has one connected component. -/
def Mono {A} (root : A) (mate : A → A) (disks : List (Disk A)) (mode : Nat → Bool) : Prop :=
  ∀ c : A → Bool, (∀ x, c x = c (mate x)) → (∀ d ∈ disks, admits mode d c = true) →
    ∀ x, c x = c root

private theorem ext_edges {A} {m : A → A} {pairs : List (A×A)} (covered : ∀ x, x ∈ wirePins pairs)
    (inverse : ∀ x, m (m x) = x) (mate : ∀ e ∈ pairs, m e.1 = e.2) (c : A→Bool) :
    Tied pairs c ↔ ∀ x, c x = c (m x) := by
  constructor
  · intro ties x
    obtain ⟨e,h,hit⟩ := List.mem_flatMap.mp (covered x)
    have linked := mate e h
    have equal := ties e h
    have back : m e.2 = e.1 := by rw [← linked,inverse]
    rcases List.mem_cons.mp hit with src|other
    · simpa [src,linked] using equal
    · have dst : x = e.2 := by simpa using other
      simpa [dst,back] using equal.symm
  · intro eqv e he; simpa only [mate e he] using eqv e.1

theorem successful_count_two {A} [DecidableEq A] (root : A) (m : A→A) (b : Disk A)
    (bs : List (Disk A)) {cmds final caps} (s : Splices m b.pins bs cmds final)
    (cl : CapPlan m 0 final caps) (unique : (allEnds b.pins bs).Nodup)
    (covered : ∀ x, x ∈ allEnds b.pins bs) (inverse : ∀ x, m (m x) = x) (mode : Nat→Bool) :
    realRun mode (.box b.id b.kind 0 0 :: cmds ++ caps.map Macro.join) (delta []) [] = 2 ↔
    Mono root m (b::bs) mode := by
  obtain ⟨marks,program,aligned,boxes,wires,actual,fresh⟩ := whole_trace b bs s cl unique
  let base : A→Bool := fun _ => false
  have actualRun := labeled_semantics aligned mode (delta []) (fun _ => 1) (by simp [delta]) base
  rw [program] at actualRun
  simp only [List.map_nil] at actualRun
  rw [actualRun,coloring_sum marks mode fresh]
  have allPins (x : A) := wires.mem_iff.mp (covered x)
  have uniform (bit : Bool) : boxTest mode (diskList marks) (fun _ => bit) = true :=
    List.all_eq_true.mpr (fun d _ => uniform_admits mode d bit)
  rw [count_two_iff root _ (wires.nodup unique) allPins _ uniform]
  have boxReq (c : A→Bool) :
      boxTest mode (diskList marks) c = true ↔ ∀ d ∈ b::bs, admits mode d c = true := by
    simp only [boxTest,List.all_eq_true]
    exact ⟨fun h d hd => h d (boxes.mem_iff.mpr hd),fun h d hd => h d (boxes.mem_iff.mp hd)⟩
  unfold Mono
  simp only [ext_edges allPins inverse actual,boxReq]

/-- Signed drawing-independent representation of a separated remainder:
the active disk is all false, some unused disk is true, and every disk
and every wire is individually monochrome. -/
private def SplitColor {A} (m : A→A) (xs : List A) (todo : List (Disk A)) (c : A→Bool) :=
  (∀ x ∈ xs, c x = false) ∧
  (∃ x ∈ allEnds xs todo, c x = true) ∧
  (∀ d ∈ todo, ∃ bit, ∀ x ∈ d.pins, c x = bit) ∧
  ∀ x ∈ allEnds xs todo, c x = c (m x)

private theorem separation {A} [DecidableEq A] {m : A→A} {xs todo}
    (stuck : Stuck m xs todo) (nd : (allEnds xs todo).Nodup)
    (closed : ∀ x ∈ allEnds xs todo, m x ∈ allEnds xs todo)
    (inverse : ∀ x, m (m x) = x) :
    ∃ c, SplitColor m xs todo c := by
  induction stuck with
  | @cut xs todo nonempty outside =>
    let tail := todo.flatMap Disk.pins
    let c : A→Bool := fun x => decide (x ∈ tail)
    have separate := (List.pairwise_append.mp nd).2.2
    have old (x) (hx : x ∈ xs) : x ∉ tail := fun hit => separate _ hx _ hit rfl
    have isolated (x) (hx : x ∈ xs) : m x ∉ tail := by
      intro h
      obtain ⟨d,hd,hpin⟩ := List.mem_flatMap.mp h
      exact outside x hx d hd hpin
    obtain ⟨b,bs,ht⟩ := List.exists_cons_of_ne_nil nonempty
    have len : 2 ≤ b.pins.length := b.size ▸ (by cases b.kind <;> decide)
    obtain ⟨x,px,hx⟩ := List.exists_cons_of_ne_nil (show b.pins ≠ [] from fun he => by simp [he] at len)
    have hit : x ∈ tail := List.mem_flatMap.mpr ⟨b,by simp [ht],by simp [hx]⟩
    refine ⟨c,(fun x hx => by simp [c,old x hx]),⟨x,List.mem_append_right _ hit,by simp [c,hit]⟩,?_,?_⟩
    · intro d hd; refine ⟨true,?_⟩; intro x hx
      have inside : x ∈ tail := List.mem_flatMap.mpr ⟨d,hd,hx⟩
      simp [c,inside]
    · intro x hx
      by_cases h : x ∈ tail
      · have good := closed x hx
        rcases List.mem_append.mp good with a|b
        · exact False.elim (isolated (m x) a (by simpa only [inverse x] using h))
        · simp [c,h,show m x ∈ tail from b]
      · have active := (List.mem_append.mp hx).resolve_right h
        simp [c,h,isolated x active]
  | @attach p u s dp d ds l r atDisk rec ih =>
    let old := allEnds (p++u::s) (dp++d::ds)
    let after := allEnds (p++(r++l)++s) (dp++ds)
    have perm : old.Perm (u::m u::after) := by
      apply List.perm_iff_count.mpr; intro k
      simp [old,after,allEnds,atDisk,List.count_cons]; omega
    have rest := perm.nodup nd
    obtain ⟨du,hnd⟩ := List.nodup_cons.mp rest
    obtain ⟨dv,nr⟩ := List.nodup_cons.mp hnd
    have kept (x) (hx : x ∈ after) : x ≠ u ∧ x ≠ m u :=
      ⟨fun he => du (List.mem_cons_of_mem _ (he ▸ hx)),fun he => dv (he ▸ hx)⟩
    have included (x) (hx : x ∈ after) : x ∈ old := perm.mem_iff.mpr (by simp [hx])
    have inside (x) (hx : x ∈ after) : m x ∈ after := by
      have ok := perm.mem_iff.mp (closed x (included x hx))
      rcases List.mem_cons.mp ok with h|more
      · exact False.elim ((kept x hx).2 ((inverse x).symm.trans (congrArg m h)))
      · rcases List.mem_cons.mp more with h|mem
        · exact False.elim ((kept x hx).1 ((inverse x).symm.trans ((congrArg m h).trans (inverse u))))
        · exact mem
    obtain ⟨c,active,⟨z,hz,hc⟩,uniform,wires⟩ := ih nr inside
    let ext := paint c u (m u) false
    have same (x) (hx : x ∈ after) : ext x = c x := by simp [ext,paint,(kept x hx).1,(kept x hx).2]
    have inActive (x) (hx : x∈p ∨ x∈s ∨ x∈l ∨ x∈r) : ext x = false := by
      have mem : x ∈ p++(r++l)++s := by
        rcases hx with h|h|h|h <;> simp [h]
      exact (same x (List.mem_append_left _ mem)).trans (active x mem)
    refine ⟨ext,?_,⟨z,included z hz,(same z hz).trans hc⟩,?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h|more
      · exact inActive _ (Or.inl h)
      · rcases List.mem_cons.mp more with rfl|h
        · simp [ext,paint]
        · exact inActive _ (Or.inr (Or.inl h))
    · intro b hb
      by_cases middle : b = d
      · subst b
        refine ⟨false,?_⟩; intro x hx
        rw [atDisk] at hx
        rcases List.mem_append.mp hx with h|more
        · exact inActive _ (Or.inr (Or.inr (Or.inl h)))
        · rcases List.mem_cons.mp more with rfl|h
          · simp [ext,paint]
          · exact inActive _ (Or.inr (Or.inr (Or.inr h)))
      · have remaining : b ∈ dp++ds := by simpa [middle] using hb
        obtain ⟨bit,constant⟩ := uniform b remaining
        exact ⟨bit,fun x hx => (same _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨b,remaining,hx⟩))).trans (constant x hx)⟩
    · intro x hx
      rcases List.mem_cons.mp (perm.mem_iff.mp hx) with rfl|more
      · simp [ext,paint]
      · rcases List.mem_cons.mp more with rfl|keep
        · simp [ext,paint,inverse]
        · exact (same _ keep).trans ((wires _ keep).trans (same _ (inside _ keep)).symm)

theorem no_connection {A} [DecidableEq A] {m : A→A} {root : A} {b : Disk A} {bs}
    (h : Stuck m b.pins bs) (nd : (allEnds b.pins bs).Nodup)
    (all : ∀ x, x∈allEnds b.pins bs) (inverse : ∀ x, m (m x)=x) (mode : Nat→Bool) :
    ¬ Mono root m (b::bs) mode := by
  obtain ⟨c,off,⟨z,_,on⟩,uniform,wires⟩ := separation h nd (fun x _ => all (m x)) inverse
  have valid (d : Disk A) (hd : d ∈ b::bs) : admits mode d c = true := by
    have flat : ∃ bit, ∀ x∈d.pins, c x = bit := by
      rcases List.mem_cons.mp hd with rfl|more
      · exact ⟨false,off⟩
      · exact uniform d more
    obtain ⟨val,same⟩ := flat
    have eqv : d.pins.map c = d.pins.map (fun _ => val) := List.map_congr_left same
    simpa only [admits,← eqv] using uniform_admits mode d val
  intro mono
  have equal := mono c (fun x => wires _ (all x)) valid
  have len : 2 ≤ b.pins.length := b.size ▸ (by cases b.kind <;> decide)
  obtain ⟨x,px,hx⟩ := List.exists_cons_of_ne_nil (show b.pins ≠ [] from fun he => by simp [he] at len)
  have low := off x (by simp [hx])
  exact Bool.noConfusion (low.symm.trans ((equal x).trans ((equal z).symm.trans on)))

theorem constant_count (mode : Nat→Bool) (yes : Bool) :
    realRun mode (constantWord yes) (delta []) [] = if yes then 2 else 4 := by
  cases yes <;> rfl

/-- Full §4 contract. The result is one choice-independent event program;
for every switch assignment separately, its strand-coloring count equals
two iff the supplied diagram is connected after making those choices. -/
theorem compile_plane_semantics {A B} [DecidableEq A] [DecidableEq B] (root : A)
    (m : A → A) (face : A → B) (faces : List B) (b : Disk A) (bs : List (Disk A))
    (unique : faces.Nodup) (plane : Cellular m face faces b.pins bs)
    (all : ∀ x, x ∈ allEnds b.pins bs) :
    ∃ cmds, compileDisks m (b::bs) = some cmds ∧ Strip.WellFormed 0 (cmds.flatMap Macro.events) ∧
      (cmds.flatMap Macro.events).length ≤ 32*(bs.length+1) ∧
      ∀ mode, realRun mode cmds (delta []) [] = 2 ↔ Mono root m (b::bs) mode := by
  obtain ⟨cmds,compiler,valid,size⟩ := compile_plane_total m face b bs unique plane
  refine ⟨cmds,compiler,valid,size,?_⟩
  intro mode
  have inv (x) := plane.inverse x (all x)
  have result := growth_correct m b.pins bs bs.length (Nat.le_refl _)
  cases hg : grow m bs.length b.pins bs with
  | fuelExhausted => simp [hg] at result
  | disconnected =>
    rw [hg] at result
    have rejected := no_connection (root := root) result plane.distinct all inv mode
    simp [compileDisks,hg] at compiler
    subst cmds; simp [constant_count,rejected]
  | success more final =>
    rw [hg] at result
    obtain ⟨caps,done,s,c⟩ := successful_plan (m:=m) b bs hg (splices_planar unique plane result)
    rw [done] at compiler
    cases compiler
    exact successful_count_two root m b bs s c plane.distinct all inv mode

end DiceReduction.Plane