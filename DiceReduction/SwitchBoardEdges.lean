import DiceReduction.SwitchBoardRoute

namespace DiceReduction
open DiceSwitch

/-- Undirected edge used on the actual board route. -/
def Uses (vs : List Visit) (p q : Square) : Prop :=
  ∃ i j : Fin vs.length, vs[i.val].square = p ∧ vs[j.val].square = q ∧ NeighborTime i j

theorem Uses.symm {vs : List Visit} {p q : Square} : Uses vs p q → Uses vs q p := by
  rintro ⟨i,j,hi,hj,h⟩
  exact ⟨j,i,hj,hi,h.symm⟩

theorem Route.uses_time {b : Board} {vs : List Visit} (r : Route b vs) {p q : Square}
    (hp : b.inside p) (hq : b.inside q) :
    Uses vs p q ↔ NeighborTime (r.time p hp) (r.time q hq) := by
  constructor
  · rintro ⟨i,j,hi,hj,h⟩
    rwa [r.unique_index i _ (hi.trans (r.time_square _ _).symm),
      r.unique_index j _ (hj.trans (r.time_square _ _).symm)] at h
  · intro h
    exact ⟨_,_,r.time_square _ _,r.time_square _ _,h⟩

theorem Uses.second_inside {b : Board} {vs : List Visit} (r : Route b vs) {p q : Square}
    (h : Uses vs p q) : b.inside q := by
  obtain ⟨_,j,_,rfl,_⟩ := h
  exact r.inside (List.getElem_mem _)

theorem Uses.grid_step {b : Board} {vs : List Visit} (r : Route b vs) {p q : Square}
    (h : Uses vs p q) : ∃ d : RollDir, d.adjacent p q := by
  obtain ⟨i,j,rfl,rfl,h⟩ := h
  rcases r.step_neighbor h with n | e | s | w
  · exact ⟨_,n.1⟩
  · exact ⟨_,e.1⟩
  · exact ⟨_,s.1⟩
  · exact ⟨_,w.1⟩

theorem Route.only_two {b : Board} {vs : List Visit} (r : Route b vs)
    {p a c q : Square} (ha : Uses vs p a) (hc : Uses vs p c)
    (ac : a ≠ c) (hq : Uses vs p q) : q = a ∨ q = c := by
  obtain ⟨i,j,hi,hj,js⟩ := ha
  obtain ⟨i',k,hi',hk,ks⟩ := hc
  obtain ⟨i'',n,hi'',hn,ns⟩ := hq
  have ii := r.unique_index i' i (hi'.trans hi.symm)
  have iii := r.unique_index i'' i (hi''.trans hi.symm)
  subst i' i''
  have jk : j.val ≠ k.val := by
    intro h; have := Fin.ext h; subst k; exact ac (hj.symm.trans hk)
  have which : n.val = j.val ∨ n.val = k.val := by
    unfold NeighborTime at js ks ns; omega
  rcases which with a | b
  · have h := Fin.ext a; subst n; exact Or.inl (hn.symm.trans hj)
  · have h := Fin.ext b; subst n; exact Or.inr (hn.symm.trans hk)

def InternalVisit (vs : List Visit) (p : Square) : Prop :=
  ∀ i : Fin vs.length, vs[i.val].square = p → 0 < i.val ∧ i.val+1 < vs.length

def UniformAt (b : Board) (p : Square) : Prop :=
  ∀ q, b.inside q → (RollDir.east.adjacent p q ∨ RollDir.west.adjacent p q) →
    b.label q = b.label p

def VerticalAt (vs : List Visit) (p : Square) : Prop :=
  Uses vs p (p.1-1,p.2) ∧ Uses vs p (p.1+1,p.2)

/-- Disallowing horizontal edges at any nonendpoint forces both vertical
    edges. Availability of the north and south grid squares follows from
    the actual route. -/
theorem Route.vertical_of_no_horizontal {b : Board} {vs : List Visit} (r : Route b vs)
    {p : Square} (hp : b.inside p) (middle : InternalVisit vs p)
    (noHoriz : ∀ q, Uses vs p q → p.1 ≠ q.1) :
    VerticalAt vs p := by
  let t := r.time p hp
  have pos : vs[t.val].square = p := r.time_square _ _
  obtain ⟨lo,hi⟩ := middle t pos
  let pr : Fin vs.length := ⟨t.val-1,by omega⟩
  let nx : Fin vs.length := ⟨t.val+1,hi⟩
  have left : pr.val+1=t.val := by dsimp [pr]; omega
  have right : t.val+1=nx.val := rfl
  have edges (i : Fin vs.length) (h : NeighborTime t i) : Uses vs p vs[i.val].square :=
    ⟨t,i,pos,rfl,h⟩
  have disallow (j : Fin vs.length) (h : NeighborTime t j)
      (same : vs[j.val].square.1 = vs[t.val].square.1) : False :=
    noHoriz _ (edges j h) ((congrArg Prod.fst pos).symm.trans same.symm)
  have verts := r.uniform_vertical pr t nx left right (fun j h s => (disallow j h s).elim)
  have N (j : Fin vs.length) (h : StepIn .north vs[t.val] vs[j.val]) :
      vs[j.val].square = (p.1-1,p.2) := by
    have adj : p.1 = vs[j.val].square.1+1 ∧ p.2 = vs[j.val].square.2 := pos ▸ h.1
    exact Prod.ext (by dsimp; omega) adj.2.symm
  have S (j : Fin vs.length) (h : StepIn .south vs[t.val] vs[j.val]) :
      vs[j.val].square = (p.1+1,p.2) := by
    have adj : p.1+1 = vs[j.val].square.1 ∧ p.2 = vs[j.val].square.2 := pos ▸ h.1
    exact Prod.ext adj.1.symm adj.2.symm
  rcases verts with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨⟨t,pr,pos,N _ a,Or.inr left⟩,⟨t,nx,pos,S _ b,Or.inl right⟩⟩
  · exact ⟨⟨t,nx,pos,N _ b,Or.inl right⟩,⟨t,pr,pos,S _ a,Or.inr left⟩⟩

theorem Route.vertical_of_uniform {b : Board} {vs : List Visit} (r : Route b vs)
    {p : Square} (hp : b.inside p) (middle : InternalVisit vs p) (same : UniformAt b p) :
    VerticalAt vs p := by
  apply r.vertical_of_no_horizontal hp middle
  intro q qused row
  obtain ⟨i,j,hi,hj,steps⟩ := qused
  have neq := r.same_row_changes steps (by simpa [hi,hj] using row)
  rw [hi,hj] at neq
  obtain ⟨d,adj⟩ := Uses.grid_step r ⟨i,j,hi,hj,steps⟩
  have hq : b.inside q := Uses.second_inside r ⟨i,j,hi,hj,steps⟩
  cases d with
  | east => exact neq (same q hq (Or.inl adj)).symm
  | west => exact neq (same q hq (Or.inr adj)).symm
  | north => have h : p.1=q.1+1 := adj.1; omega
  | south => have h : p.1+1=q.1 := adj.1; omega

end DiceReduction
