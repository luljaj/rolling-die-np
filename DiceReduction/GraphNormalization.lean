import DiceReduction.Graph

namespace DiceReduction.Graph

/-- The remaining vertices of a directed walk, including its endpoint. -/
inductive Route {V : Type} (D : V → V → Prop) (stop : V) : V → List V → Prop where
  | done : Route D stop stop []
  | move : D u v → Route D stop v xs → Route D stop u (v::xs)

def SpanningRoute {V : Type} (D : V → V → Prop) (s t : V) : Prop :=
  ∃ xs, Route D t s xs ∧ (s::xs).Nodup ∧ ∀ v, v ∈ s::xs

/-- One tour starting at a distinguished root, traversing the listed other
vertices and taking one final arc back to the root. -/
inductive TourSteps {V : Type} (D : V → V → Prop) (r : V) : V → List V → Prop where
  | close : D v r → TourSteps D r v []
  | hop : D v w → TourSteps D r w xs → TourSteps D r v (w::xs)

def HamiltonianCycle {V : Type} (D : V → V → Prop) (root : V) : Prop :=
  ∃ xs, TourSteps D root root xs ∧ (root::xs).Nodup ∧ ∀ v, v ∈ root::xs

inductive Half (V : Type) where
  | incoming (v : V)
  | outgoing (v : V)
deriving DecidableEq

/-- Split each vertex, then cut the distinguished bridge. -/
inductive CutArc {V : Type} (D : V → V → Prop) (r : V) : Half V → Half V → Prop where
  | old : D v w → CutArc D r (.outgoing v) (.incoming w)
  | bridge : v ≠ r → CutArc D r (.incoming v) (.outgoing v)

def expand {V : Type} (r : V) : List V → List (Half V)
  | [] => [.incoming r]
  | u::us => .incoming u :: .outgoing u :: expand r us

private theorem expand_walk {V D r u xs} (h : @TourSteps V D r u xs) (fresh : r ∉ xs) :
    Route (CutArc D r) (.incoming r) (.outgoing u) (expand r xs) := by
  induction h with
  | close edge => exact .move (.old edge) .done
  | hop edge _ ih =>
    apply Route.move (.old edge)
    apply Route.move (CutArc.bridge (fun eqv => fresh (by simp [eqv])))
    exact ih (fun h => fresh (List.mem_cons_of_mem _ h))

private theorem contract_walk {V D r u xs}
    (h : @Route (Half V) (CutArc D r) (.incoming r) (.outgoing u) xs) :
    ∃ us, xs = expand r us ∧ TourSteps D r u us := by
  cases h with
  | move edge rest =>
    cases edge with
    | old actual =>
      cases rest with
      | done => exact ⟨[],rfl,.close actual⟩
      | move inner suffix =>
        cases inner with
        | bridge _ =>
          obtain ⟨us,hu,hw⟩ := contract_walk suffix
          exact ⟨_::us,by simp [expand,hu],.hop actual hw⟩
termination_by xs.length

private theorem mem_expand_in {V} (r u : V) (xs : List V) :
    Half.incoming u ∈ expand r xs ↔ u = r ∨ u ∈ xs := by
  induction xs with
  | nil => simp [expand]
  | cons a as ih => simp [expand,ih, or_left_comm, or_assoc, or_comm]

private theorem mem_expand_out {V} (r u : V) (xs : List V) :
    Half.outgoing u ∈ expand r xs ↔ u ∈ xs := by
  induction xs with
  | nil => simp [expand]
  | cons a as ih => simp [expand,ih]

private theorem nodup_expand {V} (r : V) (xs : List V) :
    (expand r xs).Nodup ↔ xs.Nodup ∧ r ∉ xs := by
  induction xs with
  | nil => simp [expand]
  | cons a as ih =>
    simp only [expand,List.nodup_cons, List.mem_cons, Half.noConfusion, mem_expand_out,
      mem_expand_in, ih]
    simp [ne_comm, not_or, and_assoc, and_left_comm, and_comm]

private theorem nodup_route_expand {V} (r : V) (xs : List V) :
    (Half.outgoing r :: expand r xs).Nodup ↔ (r :: xs).Nodup := by
  simp [List.nodup_cons,mem_expand_out,nodup_expand,and_assoc, and_left_comm, and_comm]

private theorem cover_expand {V} (r : V) (xs : List V) :
    (∀ h : Half V, h ∈ Half.outgoing r :: expand r xs) ↔ ∀ u, u ∈ r::xs := by
  constructor
  · intro all u; simpa [mem_expand_out] using all (.outgoing u)
  · intro all h
    cases h with
    | incoming u => simpa [mem_expand_in] using all u
    | outgoing u => simpa [mem_expand_out] using all u

theorem split_cut_iff {V} (D : V → V → Prop) (r : V) :
    HamiltonianCycle D r ↔ SpanningRoute (CutArc D r) (.outgoing r) (.incoming r) := by
  constructor
  · rintro ⟨xs,h,nd,cov⟩
    exact ⟨expand r xs,expand_walk h (List.nodup_cons.mp nd).1,
      (nodup_route_expand r xs).mpr nd,(cover_expand r xs).mpr cov⟩
  · rintro ⟨xs,h,nd,cov⟩
    obtain ⟨us,rfl,hw⟩ := contract_walk h
    exact ⟨us,hw,(nodup_route_expand r us).mp nd,(cover_expand r us).mp cov⟩

private theorem map_route {V W R S s t xs} (g : V → W)
    (mapEdge : ∀ {v w}, R v w → S (g v) (g w)) (h : Route R t s xs) :
    Route S (g t) (g s) (xs.map g) := by
  induction h with
  | done => exact .done
  | move e _ ih => exact .move (mapEdge e) ih

private theorem map_spanning {V W R S s t} (g : V → W) (back : W → V)
    (leftInv : ∀ x, back (g x) = x) (rightInv : ∀ x, g (back x) = x)
    (mapEdge : ∀ {v w}, R v w → S (g v) (g w)) (h : SpanningRoute R s t) :
    SpanningRoute S (g s) (g t) := by
  obtain ⟨xs,p,nd,all⟩ := h
  refine ⟨xs.map g,map_route g mapEdge p,?_,?_⟩
  · exact nd.map g (fun a b hab he => hab (by simpa [leftInv] using congrArg back he))
  · intro w
    exact List.mem_map.mpr ⟨back w,all _,rightInv w⟩

/-- Outgoing halves have labels 0 through n, and incoming halves are
numbered in reverse from 2n+1 through n+1. This puts the chosen root
halves at zero and last as required by the main/proxy construction. -/
def number {n} : Half (Main n) → Main (2*n+1)
  | .outgoing v => ⟨v.val,by omega⟩
  | .incoming v => ⟨2*n+1-v.val,by omega⟩

def unnumber {n} (v : Main (2*n+1)) : Half (Main n) :=
  if small : v.val ≤ n then .outgoing ⟨v.val,by omega⟩
  else .incoming ⟨2*n+1-v.val,by omega⟩

@[simp] theorem unnumber_number {n} (h : Half (Main n)) : unnumber (number h) = h := by
  cases h with
  | outgoing v => simp [number,unnumber,Nat.le_of_lt_succ v.isLt]
  | incoming v =>
    have big : ¬ 2*n+1-v.val ≤ n := by omega
    simp [number,unnumber,big]
    apply Fin.ext; simp; omega

@[simp] theorem number_unnumber {n} (v : Main (2*n+1)) : number (unnumber v) = v := by
  unfold unnumber
  split <;> apply Fin.ext <;> simp [number] <;> omega

@[simp] theorem number_start {n} : number (.outgoing (0 : Main n)) = 0 := rfl
@[simp] theorem number_end {n} : number (.incoming (0 : Main n)) = Fin.last (2*n+1) := by
  apply Fin.ext; simp [number]

def numberedCut {n} (D : Main n → Main n → Prop)
    (u v : Main (2*n+1)) : Prop := CutArc D 0 (unnumber u) (unnumber v)

theorem cycle_iff_numbered_route {n} (D : Main n → Main n → Prop) :
    HamiltonianCycle D 0 ↔ SpanningRoute (numberedCut D) 0 (Fin.last (2*n+1)) := by
  rw [split_cut_iff]
  constructor
  · intro h
    have e {a b} (h : CutArc D 0 a b) : numberedCut D (number a) (number b) := by
      simpa [numberedCut]
    simpa using map_spanning number unnumber unnumber_number number_unnumber (@e) h
  · intro h
    have boundary := map_spanning unnumber number number_unnumber unnumber_number
      (R := numberedCut D) (S := CutArc D 0) (fun e => e) h
    rwa [← number_start, ← number_end,unnumber_number,unnumber_number] at boundary

private theorem endpoints {n} {D : Main n → Main n → Prop}
    (noOut : ∀ v, ¬ D (Fin.last n) v) (noIn : ∀ v, ¬ D v 0)
    {u v} (e : D u v) :
    ∃ i j : Fin n, i.castSucc = u ∧ j.succ = v := by
  have hlt : u.val < n := by
    by_cases he : u = Fin.last n
    · exact False.elim (noOut v (he ▸ e))
    · have he' : u.val ≠ n := fun eqv => he (Fin.ext eqv)
      omega
  have hpos : v.val ≠ 0 := fun eqv => noIn u ((Fin.ext eqv : v = 0) ▸ e)
  refine ⟨⟨u.val,hlt⟩,⟨v.val-1,by omega⟩,Fin.ext rfl,Fin.ext ?_⟩
  simp; omega

private theorem consume_route {n D s t xs} (p : @Route (Main n) D t s xs)
    (noOut : ∀ v, ¬ D (Fin.last n) v) (noIn : ∀ v, ¬ D v 0)
    {es} (prev : SourceWalk D es s) :
    ∃ full, SourceWalk D full t ∧
      t :: tailList full = xs.reverse ++ (s :: tailList es) := by
  induction p generalizing es with
  | done => exact ⟨_,prev,rfl⟩
  | move edge _ ih =>
    obtain ⟨i,j,hu,hv⟩ := endpoints noOut noIn edge
    subst_vars
    obtain ⟨full,hfull,he⟩ := ih (.next i j prev edge)
    exact ⟨full,hfull,by simpa [tailList,List.append_assoc] using he⟩

private theorem prepend_walk {n D es u} (w : @SourceWalk n D es u)
    {stop xs} (suffix : Route D stop u xs) :
    ∃ route, Route D stop 0 route ∧
      (0::route) = (tailList es).reverse ++ u::xs := by
  induction w generalizing xs with
  | start => exact ⟨_,suffix,rfl⟩
  | next i j prev edge ih =>
    obtain ⟨route,hr,he⟩ := ih (.move edge suffix)
    exact ⟨route,hr,by simpa [tailList,List.append_assoc] using he⟩

private theorem spanning_iff_indexed {n} (D : Main n → Main n → Prop)
    (noOut : ∀ v, ¬ D (Fin.last n) v) (noIn : ∀ v, ¬ D v 0) :
    SpanningRoute D 0 (Fin.last n) ↔ SourceHamiltonian D := by
  constructor
  · rintro ⟨xs,p,nd,cover⟩
    obtain ⟨full,hfull,he⟩ := consume_route p noOut noIn (.start)
    have eqv : Fin.last n :: tailList full = (0::xs).reverse := by simpa using he
    refine ⟨full,hfull,eqv ▸ (List.reverse_perm _).symm.nodup nd,?_⟩
    intro v; simpa [eqv, or_comm] using cover v
  · rintro ⟨es,p,nd,cover⟩
    obtain ⟨xs,path,he⟩ := prepend_walk p (.done)
    have eqv : 0::xs = (Fin.last n::tailList es).reverse := by simpa using he
    refine ⟨xs,path,eqv ▸ (List.reverse_perm _).symm.nodup nd,?_⟩
    intro v; simpa [eqv, or_comm] using cover v

/-- The complete vertex-choice stage starts with an ordinary, unselected
directed graph. Cyclic tours can be rooted at vertex zero. The final object
is exactly the paired-edge main/proxy multigraph for the numbered split
and cut source, with every outgoing choice restricted to an available arc. -/
theorem source_cycle_iff_proxy_tree {n} (D : Main n → Main n → Prop) :
    HamiltonianCycle D 0 ↔
      ∃ f : Choice (2*n+1), Allowed (numberedCut D) f ∧ Tree f := by
  rw [cycle_iff_numbered_route, ← source_path_iff_tree_choice, spanning_iff_indexed]
  · intro v e
    change CutArc D 0 (unnumber (Fin.last _)) _ at e
    rw [← number_end, unnumber_number] at e
    generalize hv : unnumber v = w at e
    cases e with | bridge h => exact h rfl
  · intro v e
    change CutArc D 0 _ (unnumber 0) at e
    rw [← number_start, unnumber_number] at e
    generalize hv : unnumber v = w at e
    cases e with | bridge h => exact h rfl

end DiceReduction.Graph