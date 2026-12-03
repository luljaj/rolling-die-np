import DiceReduction.PlaneTrace

namespace DiceReduction.Plane
open StrandCounts

def boxTest {A} (mode : Nat → Bool) (bs : List (Disk A)) (c : A → Bool) : Bool :=
  bs.all (fun b => admits mode b c)

def joinSum {A} [DecidableEq A] (e : A×A) (f : (A→Bool)→Nat) (c : A→Bool) : Nat :=
  f (paint c e.1 e.2 false) + f (paint c e.1 e.2 true)

def wireSum {A} [DecidableEq A] (edges : List (A×A)) (f : (A→Bool)→Nat) :
    (A → Bool) → Nat := edges.foldl (fun g e => joinSum e g) f

private theorem boxTest_unchanged {A} [DecidableEq A] {bs : List (Disk A)}
    (mode : Nat → Bool) {x y} (disjoint : ∀ d ∈ bs, x ∉ d.pins ∧ y ∉ d.pins)
    (c : A→Bool) (bit : Bool) : boxTest mode bs (paint c x y bit) = boxTest mode bs c := by
  have per (b : Disk A) (hb : b ∈ bs) : admits mode b (paint c x y bit) = admits mode b c := by
    have exclude := disjoint b hb
    have unchanged : b.pins.map (paint c x y bit) = b.pins.map c := by
      apply List.map_congr_left
      intro z hz
      have nx : z ≠ x := fun e => exclude.1 (e ▸ hz)
      have ny : z ≠ y := fun e => exclude.2 (e ▸ hz)
      simp [paint,nx,ny]
    simp [admits,unchanged]
  apply Bool.eq_iff_iff.mpr
  simp only [boxTest,List.all_eq_true]
  exact ⟨fun h b hb => (per b hb) ▸ h b hb,fun h b hb => (per b hb).symm ▸ h b hb⟩

/-- Normalize the interleaved disk tests and wire sums. The proof checks
that no earlier retired pin occurs in any later disk. -/
theorem coloring_sum {A} [DecidableEq A] (marked : List (Marked A)) (mode : Nat → Bool)
    (fresh : Fresh marked) (f : (A→Bool)→Nat) :
    labelRun mode marked f = wireSum (wireList marked)
      (fun c => if boxTest mode (diskList marked) c then f c else 0) := by
  induction marked generalizing f with
  | nil => simp [wireList,diskList,wireSum,labelRun,boxTest]
  | cons u marks ih =>
    cases u with
    | put d q i =>
      change labelRun mode marks (labelStep mode (.put d q i) f) = _
      rw [ih fresh]
      apply congrArg (wireSum (wireList marks))
      funext c
      have ht : boxTest mode (d::diskList marks) c =
          (admits mode d c && boxTest mode (diskList marks) c) := rfl
      change (if boxTest mode (diskList marks) c then labelStep mode (.put d q i) f c else 0) = _
      simp only [diskList,ht,labelStep]
      cases boxTest mode (diskList marks) c <;> cases admits mode d c <;> rfl
    | tie x y i =>
      change labelRun mode marks (joinSum (x,y) f) = _
      rw [ih fresh.2]
      change wireSum (wireList marks) _ = wireSum (wireList marks) (joinSum (x,y) _)
      apply congrArg (wireSum (wireList marks))
      funext c
      cases h : boxTest mode (diskList marks) c <;>
        simp [joinSum,boxTest_unchanged mode fresh.1,h,diskList]

/-- Every coloring of the exterior edge pairs is generated once when the
pins are distinct. The base coloring is used only outside the listed pins. -/
def configurations {A} [DecidableEq A] : List (A×A) → (A→Bool) → List (A→Bool)
  | [],c => [c]
  | (x,y)::es,c =>
    (configurations es c).flatMap (fun d => [paint d x y false,paint d x y true])

private theorem map_sum_pairs {A} (l : List A) (f g : A → Nat) :
    (l.flatMap (fun a => [f a,g a])).sum = (l.map (fun a => f a+g a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih,Nat.add_assoc]

theorem wireSum_counts {A} [DecidableEq A] (es : List (A×A)) (f : (A→Bool)→Nat) (c : A→Bool) :
    wireSum es f c = ((configurations es c).map f).sum := by
  induction es generalizing f with
  | nil => simp [wireSum,configurations]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    change wireSum es (joinSum (x,y) f) c = _
    rw [ih]
    simpa [configurations,List.map_flatMap,joinSum] using
      (map_sum_pairs (configurations es c) (fun d => f (paint d x y false)) (fun d => f (paint d x y true))).symm

def Tied {A} (edges : List (A×A)) (c : A→Bool) : Prop :=
  ∀ e ∈ edges, c e.1 = c e.2

private theorem dual_config {A} [DecidableEq A] {edges : List (A×A)} {c base : A→Bool}
    (nd : (wirePins edges).Nodup) :
    c ∈ configurations edges base ↔ Tied edges c ∧ (∀ x, x ∉ wirePins edges → c x = base x) := by
  induction edges generalizing c with
  | nil =>
    simp only [configurations,List.mem_cons,List.not_mem_nil,or_false,wirePins,List.flatMap_nil,
      not_false_eq_true,true_implies]
    constructor
    · rintro rfl; exact ⟨by simp [Tied],fun _ => rfl⟩
    · rintro ⟨_,all⟩; exact funext all
  | cons edge es ih =>
    obtain ⟨x,y⟩ := edge
    change (x::y::wirePins es).Nodup at nd
    have prv := List.nodup_cons.mp nd
    have early := List.nodup_cons.mp prv.2
    have nx : x ∉ wirePins es := fun h => prv.1 (List.mem_cons_of_mem _ h)
    have ny := early.1
    have oldends (e : A×A) (h : e∈es) : e.1 ∈ wirePins es ∧ e.2 ∈ wirePins es :=
      ⟨List.mem_flatMap.mpr ⟨e,h,by simp⟩,List.mem_flatMap.mpr ⟨e,h,by simp⟩⟩
    have apart (z) (h : z∈wirePins es) : z ≠ x ∧ z ≠ y :=
      ⟨fun eqv => nx (eqv ▸ h),fun eqv => ny (eqv ▸ h)⟩
    constructor
    · intro listed
      obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp listed
      obtain ⟨td,bd⟩ := (ih early.2).mp hd
      have one (bit : Bool) : Tied ((x,y)::es) (paint d x y bit) ∧
          ∀ z, z ∉ wirePins ((x,y)::es) → paint d x y bit z = base z := by
        constructor
        · intro e he
          rcases List.mem_cons.mp he with eqv|tail
          · subst e; simp [paint]
          · obtain ⟨a,b⟩ := oldends e tail
            simp [paint,(apart _ a).1,(apart _ a).2,(apart _ b).1,(apart _ b).2,td e tail]
        · intro z hz
          change z ∉ x::y::wirePins es at hz
          simp only [List.mem_cons,not_or] at hz
          simp [paint,hz.1,hz.2.1,bd _ hz.2.2]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl
      · exact one false
      · exact one true
    · rintro ⟨tied,extension⟩
      let earlier := fun z => if z=x ∨ z=y then base z else c z
      have etied : Tied es earlier := by
        intro e he
        obtain ⟨a,b⟩ := oldends e he
        simp [earlier,(apart _ a).1,(apart _ a).2,(apart _ b).1,(apart _ b).2,
          tied e (List.mem_cons_of_mem _ he)]
      have unchanged (z) (h : z ∉ wirePins es) : earlier z = base z := by
        by_cases hit : z=x ∨ z=y
        · simp [earlier,hit]
        · exact (if_neg hit).trans (extension z (by change z ∉ x::y::wirePins es; simp only [List.mem_cons]; intro e; exact e.elim (fun he => hit (Or.inl he)) (fun e => e.elim (fun he => hit (Or.inr he)) h)))
      have present := (ih early.2).mpr ⟨etied,unchanged⟩
      have agree : paint earlier x y (c x) = c := by
        funext z
        by_cases hit : z=x ∨ z=y
        · rcases hit with rfl|rfl
          · simp [paint]
          · simpa [paint] using tied (x,z) (List.mem_cons_self)
        · simp [paint,earlier,hit]
      apply List.mem_flatMap.mpr
      refine ⟨earlier,present,?_⟩
      cases b : c x <;> rw [b] at agree <;> simp [← agree]

private theorem configurations_distinct {A} [DecidableEq A] (edges : List (A×A)) (base : A→Bool)
    (nd : (wirePins edges).Nodup) : (configurations edges base).Nodup := by
  induction edges with
  | nil => simp [configurations]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    change (x::y::wirePins es).Nodup at nd
    obtain ⟨nx,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨ny,rest⟩ := List.nodup_cons.mp nd'
    apply List.pairwise_flatMap.mpr
    constructor
    · intro d _
      simp [List.nodup_cons]
      intro equal
      have he := congrFun equal x
      simp [paint] at he
    · apply List.Pairwise.imp_of_mem _ (ih rest)
      intro c d hc hd hne a ha b hb equal
      obtain ⟨_,ec⟩ := (dual_config rest).mp hc
      obtain ⟨_,ed⟩ := (dual_config rest).mp hd
      obtain ⟨i,hi⟩ : ∃ i, a = paint c x y i := by
        rcases List.mem_cons.mp ha with h|h
        · exact ⟨false,h⟩
        · exact ⟨true,by simpa using h⟩
      obtain ⟨j,hj⟩ : ∃ j, b = paint d x y j := by
        rcases List.mem_cons.mp hb with h|h
        · exact ⟨false,h⟩
        · exact ⟨true,by simpa using h⟩
      apply hne; funext z
      by_cases hit : z=x ∨ z=y
      · have fresh : z ∉ wirePins es := by
          rcases hit with rfl|rfl
          · exact fun hz => nx (List.mem_cons_of_mem _ hz)
          · exact ny
        exact (ec z fresh).trans (ed z fresh).symm
      · have h := congrFun (hi.symm.trans (equal.trans hj)) z
        simpa [paint,hit] using h

private theorem sum_indicator {A} (xs : List A) (ok : A → Bool) :
    (xs.map (fun x => if ok x then 1 else 0)).sum = (xs.filter ok).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : ok x <;> simp [h,ih,Nat.add_comm]

private theorem subset_length {A} [DecidableEq A] {xs ys : List A} (nd : xs.Nodup)
    (inc : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hx := inc x (by simp)
    have ⟨fresh,uniq⟩ := List.nodup_cons.mp nd
    have bound := ih (ys := ys.erase x) uniq (fun z hz =>
      (List.mem_erase_of_ne (show z ≠ x from fun he => fresh (he ▸ hz))).mpr (inc z (by simp [hz])))
    rw [List.length_erase_of_mem hx] at bound
    have pos := List.length_pos_of_mem hx; simp; omega

theorem uniform_admits {A} (mode : Nat → Bool) (d : Disk A) (b : Bool) :
    admits mode d (fun _ => b) = true := by
  have universal : ∀ kind mode b, acceptsBox kind mode (List.replicate (arity kind) b) = true := by
    intro kind; cases kind <;> decide
  have identical (xs : List A) : xs.map (fun _ => b) = List.replicate xs.length b := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.replicate_succ,ih]
  simpa [admits,identical,d.size] using universal d.kind (mode d.id) b

/-- On a nonempty finite set of pins, a two-color partition function equals
two exactly when every satisfying coloring is constant. A third accepted
coloring forces the computed count to be at least three. -/
theorem count_two_iff {A} [DecidableEq A] (root : A) (edges : List (A×A))
    (nd : (wirePins edges).Nodup) (all : ∀ x, x ∈ wirePins edges)
    (ok : (A→Bool) → Bool) (uniform : ∀ b, ok (fun _ => b) = true) (base : A→Bool) :
    wireSum edges (fun c => if ok c then 1 else 0) base = 2 ↔
      ∀ c, Tied edges c → ok c = true → ∀ u, c u = c root := by
  classical
  rw [wireSum_counts,sum_indicator]
  let accepted := (configurations edges base).filter ok
  let lo : A→Bool := fun _ => false
  let hi : A→Bool := fun _ => true
  have diff : lo ≠ hi := fun he => Bool.noConfusion (congrFun he root)
  have ndA : accepted.Nodup := (configurations_distinct edges base nd).filter _
  have member (c : A→Bool) : c ∈ accepted ↔ Tied edges c ∧ ok c = true := by
    simp only [accepted,List.mem_filter,dual_config nd]
    constructor
    · rintro ⟨⟨t,_⟩,h⟩; exact ⟨t,h⟩
    · rintro ⟨t,h⟩; exact ⟨⟨t,fun x hx => (hx (all x)).elim⟩,h⟩
  have low : lo ∈ accepted := (member _).mpr ⟨fun _ _ => rfl,uniform false⟩
  have high : hi ∈ accepted := (member _).mpr ⟨fun _ _ => rfl,uniform true⟩
  have pairND : [lo,hi].Nodup := by simp [diff]
  have both : ∀ v ∈ [lo,hi], v ∈ accepted := by simpa using And.intro low high
  constructor
  · intro size c tied good u
    have hc := (member c).mpr ⟨tied,good⟩
    by_cases same : c=lo ∨ c=hi
    · rcases same with rfl|rfl <;> rfl
    · have nd₃ : (c::[lo,hi]).Nodup := List.nodup_cons.mpr ⟨by simpa using same,pairND⟩
      have bound := subset_length nd₃ (ys := accepted)
        (fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ hc) (both z))
      change accepted.length = 2 at size
      simp at bound; omega
  · intro connected
    have upper := subset_length ndA (ys := [lo,hi]) (by
      intro c hc
      obtain ⟨tied,good⟩ := (member c).mp hc
      have same := connected c tied good
      cases bit : c root with
      | false => exact List.mem_cons.mpr (Or.inl (funext (fun x => (same x).trans bit)))
      | true => exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl (funext (fun x => (same x).trans bit)))))
    have lower := subset_length pairND both
    change accepted.length = 2
    simp at upper lower; omega

end DiceReduction.Plane