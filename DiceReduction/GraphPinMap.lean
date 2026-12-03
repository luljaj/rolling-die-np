import DiceReduction.GraphOrders
import DiceReduction.PlaneTape

namespace DiceReduction.Graph
open Plane

/-- At this stage the source reduction uses exactly one or two possible
arcs at every nonsink vertex. -/
def Small {n} (O : Options n) := ∀ i, O.arity i = 1 ∨ O.arity i = 2

def first {n O} (small : @Small n O) (i : Fin n) : Fin (O.arity i) :=
  ⟨0,by rcases small i with h|h <;> omega⟩

def second {n O} (small : @Small n O) (i : Fin n) : Fin (O.arity i) :=
  ⟨if O.arity i=2 then 1 else 0,by rcases small i with h|h <;> simp [h]⟩

def choiceOf {n O} (small : @Small n O) (mode : Nat→Bool) : Setting O :=
  fun i => if mode i.val then second small i else first small i

theorem covers_choices {n O} (small : @Small n O) (s : Setting O) :
    ∃ mode, choiceOf small mode = s := by
  let mode := fun k => if h : k<n then decide ((s ⟨k,h⟩).val=1) else false
  refine ⟨mode,funext ?_⟩
  intro i; apply Fin.ext
  have val := (s i).isLt
  rcases small i with h|h <;> by_cases q : (s i).val=1 <;>
    simp [choiceOf,mode,i.isLt,first,second,h,q] <;> omega

/-- Two consecutively numbered pins: even first, odd second. -/
def interval {n O} (c : @Contact n O) : List (Pin O) := [.even c,.odd c]

def tailBox {n O} (small : @Small n O) (i : Fin n) : Disk (Pin O) :=
  let root := Contact.root i
  let a := Contact.finger i (first small i) false
  let b := Contact.finger i (first small i) true
  let c := Contact.finger i (second small i) false
  let d := Contact.finger i (second small i) true
  if O.arity i = 2 then
    ⟨i.val,.binary,interval c ++ interval d ++ interval root ++ interval a ++ interval b,rfl⟩
  else
    ⟨i.val,.fixed,interval root ++ interval a ++ interval b,rfl⟩

def markBox {n O} (v : Vertex n) : Disk (@Pin n O) :=
  ⟨0,.mark,interval (.mark v),rfl⟩

def boxes {n O} (small : @Small n O) : List (Disk (Pin O)) :=
  (vertices n).map markBox ++ (List.finRange n).map (tailBox small)

private theorem vertex_present {n} (v : Vertex n) : v ∈ vertices n := by
  have finMem {k} (i : Fin k) : i ∈ List.finRange k := List.mem_ofFn.mpr ⟨i,rfl⟩
  cases v <;> simp [vertices,finMem]

theorem binary_cases {n O} (small : @Small n O) (i : Fin n) (two : O.arity i=2)
    (w : Fin (O.arity i)) : w=first small i ∨ w=second small i := by
  have bound := w.isLt
  by_cases zero : w.val=0
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext (by simp [second,two]; omega))

theorem binary_ne {n O} (small : @Small n O) (i : Fin n) (two : O.arity i=2) :
    first small i ≠ second small i := by
  intro he
  have impossible := congrArg Fin.val he
  simp [first,second,two] at impossible

theorem unary_only {n O} (small : @Small n O) (i : Fin n) (one : O.arity i≠2)
    (w : Fin (O.arity i)) : w=first small i := by
  have sz := (small i).resolve_right one
  apply Fin.ext
  have bound := w.isLt
  change w.val = 0
  omega

/-- A computable inverse of the fixed exterior disk permutation. -/
def prevContact {n O} (r : @DiskOrder n O) (c : Contact O) : Contact O :=
  ((allContacts O).find? (fun x => decide (r.next x = c))).getD c

theorem previous_next {n O} (r : @DiskOrder n O) (c : Contact O) :
    prevContact r (r.next c) = c := by
  have existsHit : ∃ x ∈ allContacts O, decide (r.next x = r.next c) = true :=
    ⟨c,contact_mem c,by simp⟩
  cases h : (allContacts O).find? (fun x => decide (r.next x = r.next c)) with
  | none =>
    have absent := List.find?_eq_none.mp h c (contact_mem c)
    simp at absent
  | some d =>
    have ok := List.find?_some h
    have dc := r.inj d c (by simpa using ok)
    simp [prevContact,h,dc]

theorem next_previous {n O} (r : @DiskOrder n O) (c : Contact O) : r.next (prevContact r c) = c := by
  obtain ⟨k,h⟩ := permutation_returns (allContacts O) contact_mem r.next r.inj c
  change r.next (steps r.next k c) = c at h
  rw [← h,previous_next]

def exterior {n O} (r : @DiskOrder n O) : Pin O → Pin O
  | .even c => .odd (r.next c)
  | .odd c => .even (prevContact r c)

@[simp] theorem exterior_twice {n O} (r : @DiskOrder n O) (p : Pin O) :
    exterior r (exterior r p) = p := by
  cases p <;> simp [exterior,previous_next,next_previous]

/-- A direct local check in canonical output order, which is a rotation
of the ten clockwise logical pins. -/
private def canonicalPairs (b : Bool) (x : List Bool) : Bool :=
  if b then
    (x[0]! == x[5]!) && (x[1]! == x[2]!) && (x[3]! == x[4]!) &&
    (x[6]! == x[7]!) && (x[8]! == x[9]!)
  else
    (x[0]! == x[1]!) && (x[2]! == x[3]!) && (x[4]! == x[9]!) &&
    (x[5]! == x[6]!) && (x[7]! == x[8]!)

private theorem canonical_ok (x : List Bool) (len : x.length=10) (b : Bool) :
    acceptsBox .binary b x = canonicalPairs b x := by
  have check : ∀ b : Bool, (allWords 10).all (fun v => acceptsBox .binary b v == canonicalPairs b v) = true := by
    set_option maxHeartbeats 0 in set_option maxRecDepth 20000 in decide
  exact beq_iff_eq.mp (List.all_eq_true.mp (check b) x (len ▸ word_listed x))

def Linked {n O} (mode : @Setting n O) (color : Pin O → Bool) (c : Contact O) :=
  color (.odd c) = color (.even (star mode c))

private theorem tail_constraints {n O} (small : @Small n O) (mode : Nat→Bool)
    (color : Pin O→Bool) (i : Fin n) :
    admits mode (tailBox small i) color = true ↔
      Linked (choiceOf small mode) color (.root i) ∧
      ∀ w b, Linked (choiceOf small mode) color (.finger i w b) := by
  let j := first small i
  let k := second small i
  by_cases two : O.arity i=2
  · have jk : j ≠ k := binary_ne small i two
    have kj := Ne.symm jk
    have finite : (∀ w b, Linked (choiceOf small mode) color (.finger i w b)) ↔
        (Linked (choiceOf small mode) color (.finger i j false) ∧
         Linked (choiceOf small mode) color (.finger i j true) ∧
         Linked (choiceOf small mode) color (.finger i k false) ∧
         Linked (choiceOf small mode) color (.finger i k true)) := by
      constructor
      · exact fun h => ⟨h ..,h ..,h ..,h ..⟩
      · rintro ⟨a,b,c,d⟩ w bit
        rcases binary_cases small i two w with h|h <;> subst w <;> cases bit <;> assumption
    rw [finite]
    unfold admits tailBox
    simp only [if_pos two]
    rw [canonical_ok _ (by rfl)]
    cases bit : mode i.val <;>
      simp [canonicalPairs,interval,Linked,choiceOf,star,bit,j,k, binary_ne small i two, Ne.symm (binary_ne small i two)] <;>
      (constructor <;> intro cond <;> simp only [and_assoc] at * <;> (repeat' obtain ⟨_, cond⟩ := cond) <;> (repeat' apply And.intro) <;> first | assumption | exact Eq.symm (by assumption))
  · have finite : (∀ w b, Linked (choiceOf small mode) color (.finger i w b)) ↔
        (Linked (choiceOf small mode) color (.finger i j false) ∧
         Linked (choiceOf small mode) color (.finger i j true)) := by
      constructor
      · exact fun h => ⟨h ..,h ..⟩
      · rintro ⟨a,b⟩ w bit
        rw [unary_only small i two w]; cases bit <;> assumption
    rw [finite]
    have same : second small i = first small i := unary_only small i two _
    cases bit : mode i.val <;>
      simp [admits,tailBox,two,acceptsBox,interval,Linked,choiceOf,star,j,same,bit] <;> (constructor <;> intro cond <;> simp only [and_assoc] at * <;> (repeat' obtain ⟨_, cond⟩ := cond) <;> (repeat' apply And.intro) <;> first | assumption | exact Eq.symm (by assumption))

theorem disk_constraints {n O} (small : @Small n O) (mode : Nat→Bool) (color : Pin O→Bool) :
    (∀ d ∈ boxes small, admits mode d color = true) ↔ ∀ c, Linked (choiceOf small mode) color c := by
  have finMem (i : Fin n) : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩
  have tailMem (i : Fin n) : tailBox small i ∈ boxes small := by simp [boxes,finMem]
  have markMem (v : Vertex n) : markBox v ∈ boxes small := List.mem_append_left _ (List.mem_map.mpr ⟨v,vertex_present v,rfl⟩)
  have one (v : Vertex n) : admits mode (markBox v) color = true ↔ Linked (choiceOf small mode) color (.mark v) := by
    change (_ == _) = true ↔ color (.odd (.mark v)) = color (.even (.mark v))
    exact beq_iff_eq.trans eq_comm
  constructor
  · intro h c
    cases c with
    | mark v => exact (one v).mp (h _ (markMem v))
    | root i => exact ((tail_constraints small mode color i).mp (h _ (tailMem i))).1
    | finger i w b => exact ((tail_constraints small mode color i).mp (h _ (tailMem i))).2 w b
  · intro h d hd
    rcases List.mem_append.mp hd with hm|ht
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
      exact (one v).mpr (h _)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
      exact (tail_constraints small mode color i).mpr ⟨h _,fun _ _ => h _⟩

theorem mono_iff_wired {n O} (small : @Small n O) (r : DiskOrder O) (mode : Nat→Bool) :
    Mono (.odd (.mark (.main 0))) (exterior r) (boxes small) mode ↔
      ∀ p, WiredReach r (choiceOf small mode) p := by
  let s := choiceOf small mode
  constructor
  · classical
    intro mono p
    let color := fun p => decide (WiredReach r s p)
    have bridge {a b} (ab : Wired r s a b) (ba : Wired r s b a) : color a = color b :=
      decide_eq_decide.mpr ⟨fun h => .step h ab,fun h => .step h ba⟩
    have wires (p) : color p = color (exterior r p) := by
      cases p with
      | even c => exact bridge (.outside c) (.outsideRev c)
      | odd c =>
        have back := bridge (.outsideRev (prevContact r c)) (.outside _)
        simpa [exterior,next_previous] using back
    have good := (disk_constraints small mode color).mpr (fun c => bridge (.inside c) (.insideRev c))
    have result := mono color wires good p
    have root : color (.odd (.mark (.main 0))) = true := decide_eq_true WiredReach.base
    exact of_decide_eq_true (result.trans root)
  · intro reach color wire good p
    have join := (disk_constraints small mode color).mp good
    induction reach p with
    | base => rfl
    | step _ edge ih =>
      apply Eq.trans _ ih
      cases edge with
      | inside c => exact (join c).symm
      | insideRev c => exact join c
      | outside c => exact (wire (.even c)).symm
      | outsideRev c => exact wire (.even c)

theorem source_cycle_iff_boxes {n} (D : Main n → Main n → Prop) (O : Options (2*n+1))
    (listed : ListsArcs O (numberedCut D)) (small : Small O) (r : DiskOrder O) :
    HamiltonianCycle D 0 ↔ ∃ mode, Mono (.odd (.mark (.main 0))) (exterior r) (boxes small) mode := by
  rw [source_cycle_iff_wired_pins D O listed r]
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨mode,hs⟩ := covers_choices small s
    exact ⟨mode,(mono_iff_wired small r mode).mpr (hs ▸ h)⟩
  · rintro ⟨mode,h⟩
    exact ⟨_,(mono_iff_wired small r mode).mp h⟩

private def owner {n O} (p : @Pin n O) : Sum (Vertex n) (Fin n) :=
  let c := match p with | .odd c | .even c => c
  match c with | .mark v => .inl v | .root i | .finger i _ _ => .inr i

theorem fin_unique (n) : (List.finRange n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    refine ⟨by simp [Fin.succ_ne_zero],ih.map _ (fun a b ne eqv => ne (Fin.succ_inj.mp eqv))⟩

theorem vertices_unique (n) : (vertices n).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨(fin_unique _).map _ (fun _ _ h e => h (Vertex.main.inj e)),
    (fin_unique _).map _ (fun _ _ h e => h (Vertex.proxy.inj e)),?_⟩
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  simp

private def owners (n) : List (Sum (Vertex n) (Fin n)) :=
  (vertices n).map Sum.inl ++ (List.finRange n).map Sum.inr

private theorem owners_unique (n) : (owners n).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨(vertices_unique _).map _ (fun _ _ h e => h (Sum.inl.inj e)),
    (fin_unique _).map _ (fun _ _ h e => h (Sum.inr.inj e)),?_⟩
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  simp

private def homeBox {n O} (small : @Small n O) : Sum (Vertex n) (Fin n) → Disk (Pin O)
  | .inl v => markBox v
  | .inr i => tailBox small i

private theorem boxes_of_owners {n O} (small : @Small n O) :
    boxes small = (owners n).map (homeBox small) := by
  simp [boxes,owners,List.map_map,Function.comp_def,homeBox]

private theorem owner_of_pin {n O} (small : @Small n O) (x : Sum (Vertex n) (Fin n))
    (p : Pin O) (h : p ∈ (homeBox small x).pins) : owner p = x := by
  cases x with
  | inl v => simp [homeBox,markBox,interval] at h; rcases h with rfl|rfl <;> rfl
  | inr i =>
    by_cases two : O.arity i = 2 <;> simp [homeBox,tailBox,two,interval] at h <;>
      (repeat first | obtain h|h := h | subst p | rfl)

private theorem own_nodup {n O} (small : @Small n O) (x : Sum (Vertex n) (Fin n)) :
    (homeBox small x).pins.Nodup := by
  cases x with
  | inl v => simp [homeBox,markBox,interval,List.nodup_cons]
  | inr i =>
    by_cases two : O.arity i=2
    · have ne := binary_ne small i two
      simp [homeBox,tailBox,two,interval,List.nodup_cons, ne, Ne.symm ne]
    · simp [homeBox,tailBox,two,interval,List.nodup_cons]

theorem all_pins_unique {n O} (small : @Small n O) : ((boxes small).flatMap Disk.pins).Nodup := by
  rw [boxes_of_owners,List.flatMap_map]
  apply List.pairwise_flatMap.mpr
  refine ⟨fun x _ => own_nodup small x,(owners_unique n).imp ?_⟩
  intro a b ne x hx y hy he
  exact ne ((owner_of_pin small a x hx).symm.trans (he ▸ owner_of_pin small b y hy))

theorem all_pins_present {n O} (small : @Small n O) (p : Pin O) :
    p ∈ (boxes small).flatMap Disk.pins := by
  rw [boxes_of_owners,List.flatMap_map]
  apply List.mem_flatMap.mpr
  refine ⟨owner p,?_,?_⟩
  · cases h : owner p with
    | inl v => exact List.mem_append_left _ (List.mem_map.mpr ⟨v,vertex_present v,rfl⟩)
    | inr i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)
  · cases p with
    | odd c | even c =>
      cases c with
      | mark v => simp [Function.comp_def,homeBox,owner,markBox,interval]
      | root i =>
        by_cases two : O.arity i=2 <;> simp [Function.comp_def,homeBox,owner,tailBox,two,interval]
      | finger i w bit =>
        by_cases two : O.arity i=2
        · rcases binary_cases small i two w with rfl|rfl <;> cases bit <;>
            simp [Function.comp_def,homeBox,owner,tailBox,two,interval]
        · rw [unary_only small i two w]; cases bit <;>
            simp [Function.comp_def,homeBox,owner,tailBox,two,interval]

theorem box_ids_unique {n O} (small : @Small n O) : (identifiers (boxes small)).Nodup := by
  rw [boxes_of_owners,identifiers,List.filterMap_map]
  apply List.pairwise_filterMap.mpr
  apply (owners_unique n).imp
  intro a b ne x hx y hy he
  cases a with
  | inl v => simp [Function.comp_def,homeBox,markBox] at hx
  | inr i =>
    cases b with
    | inl v => simp [Function.comp_def,homeBox,markBox] at hy
    | inr j =>
      by_cases ti : O.arity i=2 <;> by_cases tj : O.arity j=2 <;>
        simp [Function.comp_def,homeBox,tailBox,ti,tj] at hx hy
      exact ne (congrArg Sum.inr (Fin.ext (hx.trans (he.trans hy.symm))))

theorem box_count {n O} (small : @Small n O) : (boxes small).length = 3*n+1 := by
  simp [boxes,vertices]; omega

end DiceReduction.Graph