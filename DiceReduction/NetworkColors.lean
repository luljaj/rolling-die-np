import DiceReduction.PortNetwork

namespace DiceReduction.Network

def ends (ws : List Wire) : List Port := ws.flatMap fun w => [w.first,w.last]

def Agrees (c : Port → Bool) (ws : List Wire) : Prop :=
  ∀ w ∈ ws, c w.first = c w.last

def Monochrome (ws : List Wire) : Prop :=
  ∀ c, Agrees c ws → ∀ p ∈ ends ws, ∀ q ∈ ends ws, c p = c q

private theorem side_color {c : Port → Bool} {w : Wire}
    (h : c w.first = c w.last) (flip : Bool) :
    c (w.start flip) = c (w.stop flip) := by cases flip <;> first | exact h | exact h.symm

private theorem walk_colors (walk : List (Wire × Bool)) (p : Port) (c : Port → Bool)
    (agree : Agrees c (walk.map Prod.fst)) (fits : Consecutive FitsTogether walk)
    (first : ∀ q ∈ walk.head?.toList, c (q.1.start q.2) = c p) :
    ∀ x ∈ ends (walk.map Prod.fst), c x = c p := by
  match walk with
  | [] => simp [ends]
  | (w,f)::tail =>
    have cw := agree w (by simp)
    have front := first (w,f) (by simp)
    have back : c (w.stop f) = c p := (side_color cw f).symm.trans front
    have t : ∀ x ∈ ends (tail.map Prod.fst), c x = c p := by
      cases tail with
      | nil => simp [ends]
      | cons q qs =>
        apply walk_colors (q::qs) p c
        · exact fun v hv => agree v (List.mem_cons_of_mem _ hv)
        · exact fits.2
        · intro z hz
          have eq : z=q := by simpa using hz
          subst z
          exact (congrArg c fits.1).symm.trans back
    intro x hx
    rcases (List.mem_cons.mp hx) with h | h
    · subst x; cases f <;> first | exact front | exact back
    rcases (List.mem_cons.mp h) with h | h
    · subst x; cases f <;> first | exact back | exact front
    exact t _ h

theorem OneCircuit.monochrome {ws : List Wire} (hc : OneCircuit ws) : Monochrome ws := by
  obtain ⟨walk, perm, joins⟩ := hc
  intro c agree p hp q hq
  have ports : (ends (walk.map Prod.fst)).Perm (ends ws) := perm.flatMap_right _
  cases walk with
  | nil => have := ports.mem_iff.mpr hp; contradiction
  | cons v vs =>
    have all := walk_colors (v::vs) (v.1.start v.2) c (fun w hw => agree w (perm.mem_iff.mp hw))
      joins (by
        intro z hz
        have eq : z=v := by simpa using hz
        rw [eq])
    exact (all p (ports.mem_iff.mpr hp)).trans (all q (ports.mem_iff.mpr hq)).symm

private def WalkFrom : Port → List (Wire × Bool) → Prop
  | _, [] => True
  | a, (w,s)::tail => w.start s = a ∧ WalkFrom (w.stop s) tail

private theorem walkFrom_fits (a : Port) (walk : List (Wire × Bool)) (hf : WalkFrom a walk) :
    Consecutive FitsTogether walk := by
  match walk with
  | [] | [_] => trivial
  | (w,s)::v::rest => exact ⟨hf.2.1.symm, walkFrom_fits _ (v::rest) hf.2⟩

private theorem peel (ws : List Wire) (a : Port) (degree : ∀ p, (ends ws).count p ≤ 2)
    (leaf : (ends ws).count a = 1) (mono : Monochrome ws) :
    ∃ walk, (walk.map Prod.fst).Perm ws ∧ WalkFrom a walk := by
  have present : a ∈ ends ws := List.count_pos_iff.mp (by omega)
  obtain ⟨wire,hw,ha⟩ := List.mem_flatMap.mp present
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hw
  let rest := pre++post
  have perm : (pre ++ wire::post).Perm (wire::rest) := List.perm_middle
  have valid : (ends (pre ++ wire::post)).Perm (wire.first::wire.last::ends rest) :=
    perm.flatMap_right _
  have hasDir : ∃ flip : Bool, wire.start flip = a := by
    have hh : a = wire.first ∨ a = wire.last := by simpa using ha
    rcases hh with h | h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩
  obtain ⟨flip,dirEq⟩ := hasDir
  let b := wire.stop flip
  have swapped : [wire.first,wire.last].Perm [a,b] := by
    cases flip with
    | false => subst a; exact List.Perm.refl _
    | true => subst a; exact List.Perm.swap _ _ _
  have boundary : (ends (pre ++ wire::post)).Perm (a::b::ends rest) :=
    valid.trans (swapped.append_right (ends rest))
  have hd := boundary.count_eq a
  have haRest : a ∉ ends rest := by
    apply List.not_mem_of_count_eq_zero
    simp [List.count_cons] at hd
    omega
  have ab : a ≠ b := by
    intro eq; rw [← eq] at hd
    simp [List.count_cons] at hd; omega
  have monoRest : Monochrome rest := by
    intro c good p hp q hq
    let c' := fun z => if z = a then c b else c z
    have agree : Agrees c' (pre ++ wire::post) := by
      intro v hv
      rcases List.mem_cons.mp (perm.mem_iff.mp hv) with eq | hr
      · subst v
        have agreeDirs : c' (wire.start flip) = c' (wire.stop flip) := by
          change _ = c' b
          simp [dirEq,c',ab.symm]
        cases flip <;> first | exact agreeDirs | exact agreeDirs.symm
      · have one : v.first ∈ ends rest := List.mem_flatMap.mpr ⟨v,hr,by simp⟩
        have two : v.last ∈ ends rest := List.mem_flatMap.mpr ⟨v,hr,by simp⟩
        simp [c',show v.first ≠ a from fun h => haRest (h ▸ one),
          show v.last ≠ a from fun h => haRest (h ▸ two), good v hr]
    have res := mono c' agree p (boundary.mem_iff.mpr (by simp [hp]))
      q (boundary.mem_iff.mpr (by simp [hq]))
    simpa [c',show p≠a from fun h => haRest (h ▸ hp), show q≠a from fun h => haRest (h ▸ hq)]
      using res
  by_cases empty : rest = []
  · exact ⟨[(wire,flip)], by simpa [empty] using perm.symm, dirEq, trivial⟩
  have bIn : b ∈ ends rest := by
    apply Classical.byContradiction
    intro missing
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil rest empty
    have pv : v.first ∈ ends rest := List.mem_flatMap.mpr ⟨v,hv,by simp⟩
    let c := fun p => decide (p ∈ ends rest)
    have agree : Agrees c (pre ++ wire::post) := by
      intro e he
      rcases List.mem_cons.mp (perm.mem_iff.mp he) with eq | inside
      · subst e
        have pair : c (wire.start flip)=c (wire.stop flip) := by
          change _=c b; simp [c,dirEq,haRest,missing]
        cases flip <;> first | exact pair | exact pair.symm
      · have u : e.first ∈ ends rest := List.mem_flatMap.mpr ⟨_,inside,by simp⟩
        have v' : e.last ∈ ends rest := List.mem_flatMap.mpr ⟨_,inside,by simp⟩
        simp [c,u,v']
    have contradiction' := mono c agree a (boundary.mem_iff.mpr (by simp))
      v.first (boundary.mem_iff.mpr (by simp [pv]))
    simp [c,haRest,pv] at contradiction'
  have remainderDegree (p : Port) : (ends rest).count p ≤ 2 := by
    have eq := boundary.count_eq p
    have le := degree p
    simp only [List.count_cons] at eq
    omega
  have bOnce : (ends rest).count b = 1 := by
    have eq := boundary.count_eq b
    have le := degree b
    have pos := List.count_pos_iff.mpr bIn
    simp [List.count_cons,ab] at eq
    omega
  obtain ⟨trail,hp,hf⟩ := peel rest b remainderDegree bOnce monoRest
  exact ⟨(wire,flip)::trail, (hp.cons wire).trans perm.symm,dirEq,hf⟩
termination_by ws.length
decreasing_by
  have size : ws.length = pre.length + (post.length+1) := by
    have eq : ws = pre ++ wire :: post := by assumption
    rw [eq]; simp
  simp [rest]; omega

/-- For a network with a free end and at most two wires at any port,
    a single traversal exists exactly when each consistent Boolean
    coloring has the same color on all used ports. -/
theorem oneCircuit_iff_monochrome (ws : List Wire) {a : Port}
    (degree : ∀ p, (ends ws).count p ≤ 2) (leaf : (ends ws).count a = 1) :
    OneCircuit ws ↔ Monochrome ws := by
  refine ⟨OneCircuit.monochrome,fun h => ?_⟩
  obtain ⟨walk,perm,hw⟩ := peel ws a degree leaf h
  exact ⟨walk,perm,walkFrom_fits a walk hw⟩

end DiceReduction.Network
