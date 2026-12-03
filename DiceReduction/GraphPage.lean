import DiceReduction.GraphSubstitution

namespace DiceReduction.Graph.Rotation
open DiceReduction.Graph

/-- Noncrossing stars on one page of a spine cycle. Each two-arm star
encloses a page between its two sites. A four-arm star encloses a page
between its second and third sites. Disjoint blocks concatenate. -/
inductive Page (G A : Type) where
  | empty
  | append (left right : Page G A)
  | two (group : G) (a b : A) (inner : Page G A)
  | four (group : G) (a b c d : A) (inner : Page G A)

namespace Page

def word : Page G A → List A
  | .empty => []
  | .append u v => u.word ++ v.word
  | .two _ a b p => [a] ++ p.word ++ [b]
  | .four _ a b c d p => [a,b] ++ p.word ++ [c,d]

def stars : Page G A → List (G×List A)
  | .empty => []
  | .append u v => u.stars ++ v.stars
  | .two g a b p => (g,[a,b])::p.stars
  | .four g a b c d p => (g,[a,b,c,d])::p.stars

def wedges : Page G A → List A
  | .empty => []
  | .append u v => u.wedges++v.wedges
  | .two _ a _ p => a::p.wedges
  | .four _ a b c _ p => [a,b]++p.wedges++[c]

structure Entry (A : Type) where
  site : A
  low : Option A
  high : Option A

def entries (p : Page G A) (outside : Option A) : List (Entry A) :=
  match p with
  | .empty => []
  | .append u v => u.entries outside ++ v.entries outside
  | .two _ a b q =>
    [⟨a,outside,some a⟩] ++ q.entries (some a) ++ [⟨b,some a,outside⟩]
  | .four _ a b c d q =>
    [⟨a,outside,some a⟩,⟨b,some a,some b⟩] ++ q.entries (some b) ++
    [⟨c,some b,some c⟩,⟨d,some c,outside⟩]

theorem sites (p : Page G A) (outside) : (p.entries outside).map Entry.site = p.word := by
  induction p generalizing outside <;> simp [entries,word, *]

theorem census (p : Page G A) : p.wedges.length+p.stars.length=p.word.length := by
  induction p <;> simp [wedges,stars,word] at * <;> omega

theorem wedges_order (p : Page G A) : p.wedges.Sublist p.word := by
  induction p with
  | empty => exact .slnil
  | append u v a b => exact a.append b
  | two _ a b p ih =>
    exact (ih.trans (List.sublist_append_left _ [b])).cons₂ a
  | four _ a b c d p ih =>
    have last : [c].Sublist [c,d] := by simp
    exact (ih.append last).append_left [a,b]

theorem star_sites [DecidableEq A] (p : Page G A) :
    (p.stars.flatMap Prod.snd).Perm p.word := by
  apply List.perm_iff_count.mpr
  intro a
  induction p with
  | empty => rfl
  | append u v hu hv => simp [stars,word,hu,hv]
  | two g x y p ih => simp [stars,word,List.count_cons,ih] <;> omega
  | four g x y z w p ih => simp [stars,word,List.count_cons,ih]; omega

def findSite [DecidableEq A] (p : Page G A) (a : A) : Option (Entry A) :=
  (p.entries none).find? (fun e => decide (e.site=a))
def before [DecidableEq A] (p : Page G A) (a : A) := (p.findSite a).bind Entry.low
def after [DecidableEq A] (p : Page G A) (a : A) := (p.findSite a).bind Entry.high

private theorem entry_unique {xs : List (Entry A)} (nd : (xs.map Entry.site).Nodup)
    {e f} (he : e∈xs) (hf : f∈xs) (same : e.site=f.site) : e=f := by
  induction xs with
  | nil => simp at he
  | cons x xs ih =>
    have ok := List.nodup_cons.mp nd
    rcases List.mem_cons.mp he with rfl|mem₁ <;> rcases List.mem_cons.mp hf with rfl|mem₂
    · rfl
    · exact False.elim (ok.1 (same ▸ List.mem_map.mpr ⟨f,mem₂,rfl⟩))
    · exact False.elim (ok.1 (same ▸ List.mem_map.mpr ⟨e,mem₁,rfl⟩))
    · exact ih ok.2 mem₁ mem₂

theorem picked [DecidableEq A] (p : Page G A) (nd : p.word.Nodup) {e} (he : e∈p.entries none) :
    p.before e.site=e.low ∧ p.after e.site=e.high := by
  have nd' := p.sites none ▸ nd
  cases result : p.findSite e.site with
  | none => have no := List.find?_eq_none.mp result e he; simp at no
  | some f =>
    have same := List.find?_some result
    have eqv := entry_unique nd' (List.mem_of_find?_eq_some result) he (by simpa using same)
    subst f; simp [before,after,result]

/-- Along the page boundary entries make one closed walk. At each star,
the opposite sides make one closed walk in reverse arm order. -/
theorem walks (p : Page G A) (base : Option A) (lo hi : A→Option A)
    (matchSides : ∀ e∈p.entries base, lo e.site=e.low ∧ hi e.site=e.high) :
    SideWalk lo hi base p.word base ∧ ∀ star∈p.stars, SideCycle hi lo star.2.reverse := by
  induction p generalizing base with
  | empty => exact ⟨.empty _,by simp [stars]⟩
  | append l r ih₁ ih₂ =>
    have left := ih₁ base (fun e h => matchSides e (List.mem_append_left _ h))
    have right := ih₂ base (fun e h => matchSides e (List.mem_append_right _ h))
    exact ⟨left.1.join right.1,fun g h => (List.mem_append.mp h).elim (left.2 g) (right.2 g)⟩
  | two g a b p ih =>
    have aSide := matchSides ⟨a,base,some a⟩ (by simp [entries])
    have bSide := matchSides ⟨b,some a,base⟩ (by simp [entries])
    have middle := ih (some a) (fun e h => matchSides e (by simp [entries,h]))
    change lo a=base ∧ hi a=some a at aSide
    change lo b=some a ∧ hi b=base at bSide
    have first : SideWalk lo hi base [a] (some a) := by simp [aSide]
    have last : SideWalk lo hi (some a) [b] base := by simp [bSide]
    refine ⟨(first.join middle.1).join last,?_⟩
    intro star mem
    rcases List.mem_cons.mp mem with rfl|inner
    · simp [aSide,bSide]
    · exact middle.2 _ inner
  | four g a b c d p ih =>
    have aSide := matchSides ⟨a,base,some a⟩ (by simp [entries])
    have bSide := matchSides ⟨b,some a,some b⟩ (by simp [entries])
    have cSide := matchSides ⟨c,some b,some c⟩ (by simp [entries])
    have dSide := matchSides ⟨d,some c,base⟩ (by simp [entries])
    change lo a=base ∧ hi a=some a at aSide
    change lo b=some a ∧ hi b=some b at bSide
    change lo c=some b ∧ hi c=some c at cSide
    change lo d=some c ∧ hi d=base at dSide
    have inner := ih (some b) (fun e h => matchSides e (by simp [entries,h]))
    have first : SideWalk lo hi base [a,b] (some b) := by simp [aSide,bSide]
    have last : SideWalk lo hi (some b) [c,d] base := by simp [cSide,dSide]
    refine ⟨(first.join inner.1).join last,?_⟩
    intro star mem
    rcases List.mem_cons.mp mem with rfl|member
    · simp [aSide,bSide,cSide,dSide]
    · exact inner.2 _ member

def faces (p : Page G A) : List (Option A) := none :: p.wedges.map some

theorem face_unique (p : Page G A) (nd : p.word.Nodup) : p.faces.Nodup := by
  apply List.nodup_cons.mpr
  exact ⟨by simp,(nd.sublist p.wedges_order).map _ (fun _ _ ne e => ne (Option.some.inj e))⟩

theorem all_labels {p : Page G A} (base) {e} (h : e ∈ p.entries base) :
    (e.low=base ∨ ∃ a∈p.wedges, e.low=some a) ∧ (e.high=base ∨ ∃ a∈p.wedges, e.high=some a) := by
  induction p generalizing base with
  | empty => simp [entries] at h
  | append l r il ir =>
    rcases List.mem_append.mp h with left|right
    · have old := il base left
      simpa [wedges,List.mem_append] using
        (show (e.low=base ∨ ∃ a, (a∈l.wedges ∨ a∈r.wedges) ∧ e.low=some a) ∧
          (e.high=base ∨ ∃ a, (a∈l.wedges ∨ a∈r.wedges) ∧ e.high=some a) from
          ⟨old.1.imp_right (fun ⟨a,ha,he⟩ => ⟨a,Or.inl ha,he⟩),
           old.2.imp_right (fun ⟨a,ha,he⟩ => ⟨a,Or.inl ha,he⟩)⟩)
    · have old := ir base right
      exact ⟨old.1.imp_right (fun ⟨a,ha,he⟩ => ⟨a,List.mem_append_right _ ha,he⟩),
        old.2.imp_right (fun ⟨a,ha,he⟩ => ⟨a,List.mem_append_right _ ha,he⟩)⟩
  | two g a b p ih =>
    simp only [entries,List.singleton_append,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|inside)|rfl
    · simp [wedges]
    · have sub := ih (some a) inside
      have ext (v) (inside : v=some a ∨ ∃ x∈p.wedges,v=some x) :
          v=base ∨ ∃ x∈(Page.two g a b p).wedges,v=some x := by
        rcases inside with rfl|⟨x,h,rfl⟩ <;> simp [wedges, *]
      exact ⟨ext _ sub.1,ext _ sub.2⟩
    · simp [wedges]
  | four g a b c d p ih =>
    simp only [entries,List.cons_append,List.nil_append,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|inside|rfl|rfl
    · simp [wedges]
    · simp [wedges]
    · have sub := ih (some b) inside
      have ext (v) (inside : v=some b ∨ ∃ x∈p.wedges,v=some x) :
          v=base ∨ ∃ x∈(Page.four g a b c d p).wedges,v=some x := by
        rcases inside with rfl|⟨x,h,rfl⟩ <;> simp [wedges, *]
      exact ⟨ext _ sub.1,ext _ sub.2⟩
    · simp [wedges]
    · simp [wedges]

theorem wedge_seen {p : Page G A} (base) (a) (ha : a∈p.wedges) :
    ∃ e∈p.entries base, e.high = some a := by
  induction p generalizing base with
  | empty => simp [wedges] at ha
  | append l r il ir =>
    rcases List.mem_append.mp ha with hl|hr
    · obtain ⟨e,h,eqv⟩ := il base hl; exact ⟨e,List.mem_append_left _ h,eqv⟩
    · obtain ⟨e,h,eqv⟩ := ir base hr; exact ⟨e,List.mem_append_right _ h,eqv⟩
  | two g u v p ih =>
    rcases List.mem_cons.mp ha with rfl|inner
    · exact ⟨⟨a,base,some a⟩,by simp [entries],rfl⟩
    · obtain ⟨e,h,eqv⟩ := ih (some u) inner
      exact ⟨e,by simp [entries,h],eqv⟩
  | four g u v w x p ih =>
    simp [wedges] at ha
    rcases ha with rfl|rfl|inner|rfl
    · exact ⟨⟨a,base,some a⟩,by simp [entries],rfl⟩
    · exact ⟨⟨a,some u,some a⟩,by simp [entries],rfl⟩
    · obtain ⟨e,h,eqv⟩ := ih (some v) inner; exact ⟨e,by simp [entries,h],eqv⟩
    · exact ⟨⟨a,some v,some a⟩,by simp [entries],rfl⟩

end Page
end DiceReduction.Graph.Rotation