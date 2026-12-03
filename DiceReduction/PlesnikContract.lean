import DiceReduction.GraphSubstitution

namespace DiceReduction.Graph.Rotation

/-- Contract every spoke of a family of vertex-disjoint stars at once.
Each spoke has its own trivalent site, with two surviving directed-edge
stubs. The internal spoke darts are tagged false at the star and true
at the site. Rotating a site ring makes its spoke first. -/
structure Spokes (D P : Type) where
  other : List (List D)
  centers : List (List P)
  sites : List P
  first : P → D
  last : P → D
  mate : D → D

namespace Spokes

def siteRow (p : Spokes D P) (i : P) : List (D ⊕ (P × Bool)) :=
  [.inr (i,true),.inl (p.first i),.inl (p.last i)]
def starRow (xs : List P) : List (D ⊕ (P × Bool)) := xs.map (fun i => .inr (i,false))
def doubled (p : Spokes D P) (xs : List P) := xs.flatMap (fun i => [p.first i,p.last i])

def initialRows (p : Spokes D P) :=
  p.other.map (List.map Sum.inl) ++ p.centers.map (starRow (D:=D)) ++ p.sites.map p.siteRow

def core (R : Map (D ⊕ (P × Bool)) F) (p : Spokes D P) : Map D F where
  rings := p.other ++ p.centers.map p.doubled
  mate := p.mate
  face d := R.face (.inl d)
  faces := R.faces

/-- Rotations and endpoints of each spoke before contraction. Row order
and the first dart in a ring may be chosen when presenting the source map. -/
structure Fits (R : Map (D ⊕ (P × Bool)) F) (p : Spokes D P) : Prop where
  rows : R.rings.Perm p.initialRows
  paired : ∀ d,R.mate (.inl d)=.inl (p.mate d)
  spoke : ∀ i b,R.mate (.inr (i,b))=.inr (i,!b)
  allSites : ∀ i,i∈p.sites
  incidences : p.centers.flatten.Perm p.sites

private def retain : D ⊕ (P × Bool) → Option D
  | .inl d => some d | .inr _ => none

private theorem filter_rows {A B} (f : A→Option B) (xss : List (List A)) :
    xss.flatten.filterMap f=(xss.map (List.filterMap f)).flatten := by
  induction xss with
  | nil => rfl
  | cons x xs ih => simp [List.filterMap_append,ih]

private theorem perm_survive (R : Map (D ⊕ (P × Bool)) F) (p : Spokes D P) (h : Fits R p) :
    (R.rings.flatten.filterMap retain).Perm (p.core R).rings.flatten := by
  have same := (h.rows.flatten.filterMap retain)
  apply same.trans
  have other : (p.other.map (List.map (Sum.inl (β:=P×Bool)))).flatten.filterMap retain=p.other.flatten := by
    rw [filter_rows,List.map_map]; simp [Function.comp_def,List.filterMap_map,retain]
  have centers : (p.centers.map (starRow (D:=D))).flatten.filterMap retain=[] := by
    rw [filter_rows,List.map_map]; simp [starRow,Function.comp_def,List.filterMap_map,retain]
  have sites : (p.sites.map p.siteRow).flatten.filterMap retain = p.doubled p.sites := by
    rw [filter_rows,List.map_map]; rfl
  have blocks : (p.centers.map p.doubled).flatten=p.doubled p.centers.flatten := by
    induction p.centers with
    | nil => rfl
    | cons x xs ih => simp [doubled,List.flatMap_append] at ih ⊢; exact ih
  simp only [initialRows,core,List.flatten_append,List.filterMap_append,other,centers,sites,
    List.append_nil,blocks]
  exact List.Perm.append_left _ (h.incidences.symm.flatMap_right _)

private theorem star_walk {D P F} (R : Map (D ⊕ (P × Bool)) F) (p : Spokes D P)
    (h : Fits R p) (s : Sphere R) {t u} (xs : List P)
    (w : SideWalk R.face (fun d=>R.face (R.mate d)) t (starRow xs) u) :
    SideWalk (p.core R).face (fun d=>(p.core R).face (p.mate d)) t (p.doubled xs) u := by
  induction xs generalizing t with
  | nil => exact (w.at_nil ▸ SideWalk.empty _)
  | cons i xs ih =>
    obtain ⟨eq,tail⟩ := side_walk_cons.mp w
    have loc := s.cycles (p.siteRow i) (h.rows.mem_iff.mpr (by
      simp [initialRows,h.allSites]))
    simp only [siteRow,side_cycle_cons,side_walk_cons,side_walk_nil,h.spoke,h.paired,Bool.not_true] at loc
    obtain ⟨a,b,c⟩ := loc
    change SideWalk _ _ t (p.first i :: p.last i :: p.doubled xs) u
    apply side_walk_cons.mpr
    refine ⟨a.trans eq,side_walk_cons.mpr ⟨b,?_⟩⟩
    change SideWalk _ _ (R.face (.inl (p.mate (p.last i)))) _ _
    rw [c]
    apply ih
    simpa only [h.spoke,Bool.not_false] using tail

private theorem doubled_length (p : Spokes D P) (xs) : (p.doubled xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [doubled,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

private theorem old_walk (R : Map (D ⊕ (P × Bool)) F) (p : Spokes D P)
    (h : Fits R p) {t u} {ds : List D}
    (w : SideWalk R.face (fun d => R.face (R.mate d)) t (ds.map Sum.inl) u) :
    SideWalk (p.core R).face (fun d => (p.core R).face (p.mate d)) t ds u := by
  induction ds generalizing t with
  | nil => exact w.at_nil ▸ SideWalk.empty _
  | cons d ds ih =>
    obtain ⟨a,b⟩ := side_walk_cons.mp w
    exact side_walk_cons.mpr ⟨a,ih (by simpa only [h.paired] using b)⟩

theorem sphere (R : Map (D ⊕ (P × Bool)) F) (p : Spokes D P)
    (h : Fits R p) (s : Sphere R) : Sphere (p.core R) := by
  have perms := perm_survive R p h
  have corner (i : P) := s.cycles (p.siteRow i) (h.rows.mem_iff.mpr
    (by simp [initialRows,h.allSites]))
  refine ⟨perms.nodup ?_,?_,?_,?_,?_,s.unique,fun d => s.listed (.inl d),?_,?_⟩
  · apply s.distinct.filterMap retain
    intro a b ne x hx y hy eq
    subst y
    cases a <;> cases b <;> simp [retain] at hx hy <;> simp_all
  · intro d; apply perms.mem_iff.mp
    exact List.mem_filterMap.mpr ⟨.inl d,s.complete _,rfl⟩
  · intro d
    have eq := s.inverse (.inl d)
    simpa only [h.paired,Sum.inl.injEq] using eq
  · intro d same
    apply s.proper (.inl d)
    rw [h.paired]; exact congrArg Sum.inl same
  · intro row belongs
    rcases List.mem_append.mp belongs with old|new
    · have w := s.cycles (row.map Sum.inl) (h.rows.mem_iff.mpr
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,old,rfl⟩))))
      obtain ⟨t,walk⟩ := w
      exact ⟨t,old_walk R p h walk⟩
    · obtain ⟨xs,mem,rfl⟩ := List.mem_map.mp new
      obtain ⟨t,w⟩ := s.cycles (starRow xs) (h.rows.mem_iff.mpr
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩))))
      exact ⟨t,star_walk R p h s xs w⟩
  · intro f hf
    obtain ⟨d,hit⟩ := s.attained f hf
    rcases d with d|⟨i,b⟩
    · exact ⟨d,hit⟩
    · have cyl := corner i
      simp only [siteRow,side_cycle_cons,side_walk_cons,side_walk_nil,h.spoke,h.paired,Bool.not_true] at cyl
      cases b with
      | false => exact ⟨p.first i,cyl.1.trans hit⟩
      | true => exact ⟨p.mate (p.last i),cyl.2.2.trans hit⟩
  · have e := s.euler
    have nr := h.rows.length_eq
    have nd := h.rows.flatten.length_eq
    have ns := h.incidences.length_eq
    have old : (p.other.map (List.map (Sum.inl (β:=P×Bool)))).flatten.length=p.other.flatten.length := by
      simp [List.length_flatten,List.map_map,Function.comp_def]
    have star : (p.centers.map (starRow (D:=D))).flatten.length=p.centers.flatten.length := by
      simp [List.length_flatten,List.map_map,Function.comp_def,starRow]
    have sites : (p.sites.map p.siteRow).flatten.length=3*p.sites.length := by
      simp [List.length_flatten,List.map_map,Function.comp_def,siteRow,List.map_const',Nat.mul_comm]
    have expand (xss : List (List P)) : (xss.map p.doubled).flatten.length=2*xss.flatten.length := by
      induction xss with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons,List.flatten_cons,List.length_append,doubled_length,ih];omega
    simp only [initialRows,List.length_append,List.length_map] at nr
    simp only [initialRows,List.flatten_append,List.length_append,old,star,sites] at nd
    simp only [core,List.length_append,List.length_map,List.flatten_append,expand]
    omega

end Spokes
end DiceReduction.Graph.Rotation

