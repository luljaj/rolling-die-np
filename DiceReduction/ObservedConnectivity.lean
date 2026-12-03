import DiceReduction.ObservedSections
import DiceReduction.NetworkDegree

namespace DiceReduction.Network
open DiceSwitch

private theorem used_excludes_closed {b : Board} {vs} (r : Route b vs) (bad : Square → Prop)
    (closed : ∀ p, bad p → ∃ a b, bad a ∧ bad b ∧ a≠b ∧ Uses vs p a ∧ Uses vs p b)
    (p : Square) (hp : bad p) : False := by
  let inside := fun i : Fin vs.length => bad vs[i.val].square
  have neighbors (i : Fin vs.length) (hi : inside i) := closed _ hi
  have none := simple_path_excludes_closed_component (fun i : Fin vs.length => i.val)
    (fun {_ _} h => Fin.ext h) inside (by
      intro i hi
      obtain ⟨a,b,ha,hb,diff,⟨ia,ja,eia,eja,na⟩,⟨ib,jb,eib,ejb,nb⟩⟩ := neighbors i hi
      have ai := r.unique_index ia i eia
      have bi := r.unique_index ib i eib
      subst ia; subst ib
      refine ⟨ja,jb,?_,?_,?_,na.symm,nb.symm⟩
      · change bad vs[ja.val].square
        rwa [eja]
      · change bad vs[jb.val].square
        rwa [ejb]
      · intro eq; subst jb; exact diff (eja.symm.trans ejb))
  obtain ⟨_,_,_,_,_,⟨i,_,eq,_,_⟩,_⟩ := closed _ hp
  apply none i
  change bad vs[i.val].square
  rwa [eq]

private theorem on_wire {ws : List Wire} {port : Port} :
    port∈ends ws ↔ ∃ w∈ws, port=w.first ∨ port=w.last := by
  simp [ends]

private theorem piece_wire {b ws region} (s : Section b ws region) {p : PhysicalPiece} (hp : p∈s.pieces) :
    p.wire∈ws := s.shapes.mem_iff.mp (List.mem_map.mpr ⟨_,hp,rfl⟩)

private theorem other_incidence {b ws} (s : Section b ws b.squares) (p : PhysicalPiece)
    (hp : p∈s.pieces) (distinct : p.wire.first≠p.wire.last) (port : Port)
    (degree : (ends ws).count port=2) :
    ∃ q∈s.pieces, q≠p ∧ (port=q.wire.first ∨ port=q.wire.last) := by
  obtain ⟨pre,post,split⟩ := List.append_of_mem hp
  have order : s.pieces.Perm (p::(pre++post)) := split ▸ List.perm_middle
  have nd := order.nodup_iff.mp (s.uniqueOwnership (List.Perm.refl _)).1
  have wirePerm := (order.map PhysicalPiece.wire).symm.trans s.shapes
  have endPerm := wirePerm.flatMap_right (fun w => [w.first,w.last])
  have count := endPerm.count_eq port
  change (p.wire.first :: p.wire.last :: ends ((pre++post).map PhysicalPiece.wire)).count port =
    (ends ws).count port at count
  rw [degree] at count
  have mem : port ∈ ends ((pre++post).map PhysicalPiece.wire) := by
    apply List.count_pos_iff.mp
    by_cases a : port=p.wire.first <;> by_cases z : port=p.wire.last
    · exact (distinct (a.symm.trans z)).elim
    all_goals simp only [List.count_cons,beq_iff_eq,ite_true,ite_false] at count
    all_goals split at count <;> split at count <;> first | omega | exact (distinct (by solve_by_elim [Eq.trans,Eq.symm])).elim
  obtain ⟨_,hm,e⟩ := on_wire.mp mem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  refine ⟨q,order.mem_iff.mpr (List.mem_cons_of_mem _ hq),?_,e⟩
  rintro rfl
  exact (List.nodup_cons.mp nd).1 hq

private theorem within_piece {b ws} (s : Section b ws b.squares) {p : PhysicalPiece}
    (hp : p∈s.pieces) {i j : Nat} (hj : j<p.visits.length) (ij : i<j) :
    p.visits[i].square≠p.visits[j].square := by
  have whole := s.partition.nodup_iff.mpr b.squares_nodup
  have nd : (s.pieces.flatMap (fun z => z.visits.map Visit.square)).Nodup := by
    simpa [List.map_flatten,List.flatMap_def,List.map_map,Function.comp_def] using whole
  have own := (List.pairwise_flatMap.mp nd).1 p hp
  have sep := List.pairwise_iff_getElem.mp own i j (by simp;omega) (by simp;omega) ij
  simpa using sep

private theorem end_visit {b ws region} (s : Section b ws region) {p : PhysicalPiece}
    (hp : p∈s.pieces) {port : Port} (eq : port=p.wire.first ∨ port=p.wire.last) :
    ∃ v∈p.visits, Touches port v := by
  have positive := List.length_pos_iff.mpr (s.valid p hp).nonempty
  rcases eq with rfl|rfl
  · exact ⟨p.visits[0],List.getElem_mem _,(s.aligned p hp).first _ (by
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem])⟩
  · exact ⟨p.visits[p.visits.length-1],List.getElem_mem _,(s.aligned p hp).last _ (by
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem])⟩

/-- A disconnected color class would induce a nonempty closed degree-two set
    in a simple path. The seam hypotheses identify exactly the second neighbor
    at each end of each strand in that class. -/
theorem ObservedSection.monochrome_of_route {b vs ws} (s : ObservedSection b vs ws b.squares)
    (r : Route b vs) (distinct : ∀ wire∈ws, wire.first≠wire.last)
    (paired : ∀ y x, Port.seam y x∈ends ws → (ends ws).count (.seam y x)=2)
    (joined : ∀ y x, Port.seam y x∈ends ws → ∀ u v : Visit,
      Touches (.seam y x) u → Touches (.seam y x) v → u.square≠v.square → Uses vs u.square v.square)
    (same : ∀ c, Agrees c ws → c (.endpoint false)=c (.endpoint true)) : Monochrome ws := by
  intro color agrees
  let wrong := fun p : PhysicalPiece => color p.wire.first≠color (.endpoint false)
  let bad := fun square : Square => ∃ p∈s.pieces, wrong p ∧ ∃ v∈p.visits, v.square=square
  have belongs {p : PhysicalPiece} (hp : p∈s.pieces) (h : wrong p) {v} (hv : v∈p.visits) :
      bad v.square := ⟨p,hp,h,v,hv,rfl⟩
  obtain ⟨_,different⟩ := s.uniqueOwnership (List.Perm.refl _)
  have close (sq : Square) (h : bad sq) :
      ∃ a b, bad a ∧ bad b ∧ a≠b ∧ Uses vs sq a ∧ Uses vs sq b := by
    obtain ⟨p,hp,hw,v,hv,rfl⟩ := h
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
    obtain ⟨traced,long⟩ := s.traced p hp
    have wire := piece_wire s.toSection hp
    have colorAt {port : Port} (inc : port=p.wire.first ∨ port=p.wire.last) :
        color port=color p.wire.first := inc.elim (fun e => congrArg color e)
          (fun e => (congrArg color e).trans (agrees _ wire).symm)
    have across (port : Port) (inc : port=p.wire.first ∨ port=p.wire.last)
        (touch : Touches port p.visits[i]) (j : Nat) (hj : j<p.visits.length)
        (edge : Uses vs p.visits[i].square p.visits[j].square) :
        ∃ a b, bad a ∧ bad b ∧ a≠b ∧ Uses vs p.visits[i].square a ∧ Uses vs p.visits[i].square b := by
      cases port with
      | endpoint e =>
        have eq := colorAt inc
        exact (hw (eq.symm.trans (by cases e with
          | false => rfl
          | true => exact (same color agrees).symm))).elim
      | seam y x =>
        have used := on_wire.mpr ⟨_,wire,inc⟩
        obtain ⟨q,hq,ne,incq⟩ := other_incidence s.toSection p hp (distinct _ wire) _ (paired y x used)
        obtain ⟨u,hu,tq⟩ := end_visit s.toSection hq incq
        have cq : color (.seam y x)=color q.wire.first := incq.elim (fun e => congrArg color e)
          (fun e => (congrArg color e).trans (agrees _ (piece_wire s.toSection hq)).symm)
        have wq : wrong q := fun eq => hw ((colorAt inc).symm.trans (cq.trans eq))
        refine ⟨p.visits[j].square,u.square,belongs hp hw (List.getElem_mem _),belongs hq wq hu,
          different hp hq ne.symm (List.getElem_mem _) hu,edge,?_⟩
        exact joined y x used _ _ touch tq (different hp hq ne.symm (List.getElem_mem _) hu)
    by_cases first : i=0
    · subst i
      exact across p.wire.first (Or.inl rfl) ((s.aligned p hp).first _ (by
        rw [List.head?_eq_getElem?,List.getElem?_eq_getElem])) 1 (by omega) (traced.at_pair 0 (by omega))
    have before : Uses vs p.visits[i].square p.visits[i-1].square := by
      have e := (traced.at_pair (i-1) (by omega)).symm
      simpa [show i-1+1=i by omega] using e
    by_cases after : i+1<p.visits.length
    · exact ⟨_,_,belongs hp hw (List.getElem_mem (n:=i-1) (by omega)),belongs hp hw (List.getElem_mem after),
        within_piece s.toSection hp after (by omega),before,traced.at_pair i after⟩
    · exact across p.wire.last (Or.inr rfl) ((s.aligned p hp).last _ (by
        rw [List.getLast?_eq_getElem?,show p.visits.length-1=i by omega,List.getElem?_eq_getElem]))
        (i-1) (by omega) before
  have all (port : Port) (used : port∈ends ws) : color port=color (.endpoint false) := by
    obtain ⟨a,ha,inc⟩ := on_wire.mp used
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (s.shapes.mem_iff.mpr ha)
    have base : color p.wire.first=color (.endpoint false) := by
      apply Classical.byContradiction
      intro diff
      have long := (s.traced p hp).2
      exact used_excludes_closed r bad close _ (belongs hp diff (List.getElem_mem (n:=0) (by omega)))
    rcases inc with rfl|rfl
    · exact base
    · exact (agrees _ ha).symm.trans base
  exact fun p hp q hq => (all p hp).trans (all q hq).symm

end DiceReduction.Network
