import DiceReduction.PlesnikSurfaceRead

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation

/-- Numbering the rows of a spherical map already determines the unique vertex
owning any dart. -/
theorem dart_owner_unique {R : Rotation.Map D K} (sph : Sphere R) (row : Fin n→List D)
    (rows : R.rings.Perm ((List.finRange n).map row)) {u v : Fin n} {d : D}
    (a : d∈row u) (b : d∈row v) : u=v := by
  have dist := rows.flatten.nodup sph.distinct
  change ((List.finRange n).flatMap row).Nodup at dist
  have pairs := (List.pairwise_flatMap.mp dist).2
  have disj {x y : Fin n} (lt : x.val<y.val) (hx : d∈row x) (hy : d∈row y) : False := by
    have h := List.pairwise_iff_getElem.mp pairs x.val y.val (by simp) (by simp) lt
    simp only [List.getElem_finRange] at h
    exact h d hx d hy rfl
  apply Fin.ext
  by_cases lt : u.val<v.val
  · exact (disj lt a b).elim
  · by_cases gt : v.val<u.val
    · exact (disj gt b a).elim
    · omega

private theorem fan_distinct (p : Ports A) : p.list.Nodup := by
  obtain ⟨a,e,ne⟩ := p
  cases e with
  | none => simp [Ports.list]
  | some b => simp only [Ports.list,Option.toList_some,List.nodup_cons,List.mem_singleton,List.nodup_nil,not_false_eq_true,true_and,and_true,List.not_mem_nil]; exact fun h=>ne (congrArg some h.symm)

/-- A witness for each directed arrow consists of a source dart, its mate
at the destination, and opposite orientation bits. The bit distinguishes
oppositely directed arcs even if they join the same two vertices. -/
structure ArcWitnesses {D K} (R : Rotation.Map D K) (I : Incidence n) where
  row : Fin n→List D
  rows : R.rings.Perm ((List.finRange n).map row)
  outgoing : D → Bool
  covers : ∀ u v,I.relation u v → ∃ d∈row u, R.mate d∈row v ∧ outgoing d=true ∧ outgoing (R.mate d)=false

namespace ArcWitnesses
variable {R : Rotation.Map D K} {I : Incidence n}

private def leads [DecidableEq D] (w : ArcWitnesses R I) (v : Fin n) (d : D) :=
  w.outgoing d && !w.outgoing (R.mate d) && (w.row v).any (fun x => decide (x=R.mate d))

private theorem leads_spec [DecidableEq D] (w : ArcWitnesses R I) (v : Fin n) (d : D) :
    w.leads v d=true ↔ R.mate d∈w.row v ∧ w.outgoing d=true ∧ w.outgoing (R.mate d)=false := by
  simp only [leads,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,decide_eq_true_eq,exists_eq_right]
  exact ⟨fun ⟨⟨a,b⟩,c⟩=>⟨c,a,b⟩,fun ⟨c,a,b⟩=>⟨⟨a,b⟩,c⟩⟩

def edge [DecidableEq D] (w : ArcWitnesses R I) (fallback : D) (u v : Fin n) :=
  ((w.row u).find? (w.leads v)).getD fallback

theorem edge_spec [DecidableEq D] (w : ArcWitnesses R I) (fallback : D) {u v : Fin n}
    (h : I.relation u v) :
    let d := w.edge fallback u v
    d∈w.row u ∧ R.mate d∈w.row v ∧ w.outgoing d=true ∧ w.outgoing (R.mate d)=false := by
  obtain ⟨d,inU,good⟩ := w.covers u v h
  cases found : (w.row u).find? (w.leads v) with
  | none =>
    have fail := List.find?_eq_none.mp found d inU
    rw [(w.leads_spec v d).mpr good] at fail
    contradiction
  | some z =>
    simpa only [edge,found,Option.getD_some] using
      And.intro (List.mem_of_find?_eq_some found) ((w.leads_spec v z).mp (List.find?_some found))

def readDart [DecidableEq D] (w : ArcWitnesses R I) (fallback : D) : SourceDart (Fin n)→D
  | .outgoing u v => w.edge fallback u v
  | .incoming u v => R.mate (w.edge fallback u v)

private theorem incoming_rel {v u : Fin n} (h : u∈(I.incoming v).list) : I.relation u v :=
  (I.arcs u v).mpr h

/-- Recover all ordered row data by bounded search in the three-entry rows.
Only existence of a correctly oriented geometric edge is required per arc. -/
def unordered [DecidableEq D] (w : ArcWitnesses R I) (fallback : D) (sph : Sphere R)
    (sizes : ∀ v,(sourceRing I v).length=(w.row v).length) : UnorderedRows R I where
  dart := w.readDart fallback
  row := w.row
  rows := w.rows
  mates := fun _ _=>rfl
  incidence v := by
    let e := w.edge fallback
    let inc := fun u=>R.mate (e u v)
    let out := e v
    have own {u t : Fin n} {d : D} := @dart_owner_unique _ _ n R sph w.row w.rows u t d
    have injectIn {x y} (hx : x∈(I.incoming v).list) (hy : y∈(I.incoming v).list)
        (eqv : inc x=inc y) : x=y := by
      have eqd : e x v=e y v := by simpa only [inc,sph.inverse] using congrArg R.mate eqv
      have a := (w.edge_spec fallback (incoming_rel hx)).1
      have b := (w.edge_spec fallback (incoming_rel hy)).1
      change e x v∈w.row x at a
      change e y v∈w.row y at b
      rw [eqd] at a
      exact own a b
    have injectOut {x y} (hx : x∈(I.outgoing v).list) (hy : y∈(I.outgoing v).list)
        (eqv : out x=out y) : x=y := by
      have a := (w.edge_spec fallback (u:=v) (v:=x) hx).2.1
      have b := (w.edge_spec fallback (u:=v) (v:=y) hy).2.1
      change R.mate (out x)∈w.row x at a
      change R.mate (out y)∈w.row y at b
      rw [eqv] at a
      exact own a b
    have shape : (sourceRing I v).map (w.readDart fallback) =
        (I.incoming v).list.map inc ++ (I.outgoing v).list.map out := by
      simp [sourceRing,List.map_append,List.map_map,Function.comp_def,inc,out,e,readDart]
    apply List.Perm.symm
    apply Verifier.perm_of_nodup_subset_length
    · rw [shape]
      apply List.pairwise_append.mpr
      refine ⟨List.pairwise_map.mpr ((fan_distinct _).imp_of_mem (fun hx hy ne eqv=>ne (injectIn hx hy eqv))),
        List.pairwise_map.mpr ((fan_distinct _).imp_of_mem (fun hx hy ne eqv=>ne (injectOut hx hy eqv))),?_⟩
      intro a ha b hb eqv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      have neg := (w.edge_spec fallback (incoming_rel hx)).2.2.2
      have pos := (w.edge_spec fallback (u:=v) (v:=y) hy).2.2.1
      exact Bool.noConfusion (neg.symm.trans ((congrArg w.outgoing eqv).trans pos))
    · rw [shape]
      intro d hd
      rcases List.mem_append.mp hd with a|b
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
        exact (w.edge_spec fallback (incoming_rel hx)).2.1
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp b
        exact (w.edge_spec fallback (u:=v) (v:=x) hx).1
    · simpa using sizes v

def cubicRows [DecidableEq D] (w : ArcWitnesses R I) (root : Fin n) (sph : Sphere R)
    (geom : CubicRows R.rings) (graph : ∀ v,(sourceRing I v).length=3) : UnorderedRows R I := by
  have size (v : Fin n) : (w.row v).length=3 :=
    geom _ (w.rows.mem_iff.mpr (List.mem_map.mpr ⟨v,fin_present v,rfl⟩))
  have existsD : w.row root≠[] := by
    intro eqv
    have impossible := size root
    rw [eqv] at impossible
    contradiction
  exact w.unordered ((w.row root).head existsD) sph (fun v=>(graph v).trans (size v).symm)

end ArcWitnesses

theorem numbered_triples (F : Formula n) (v : Fin (numbering F).size) :
    (sourceRing (Degree.incidence F (fun _=>false) (fun _=>false)) v).length=3 := by
  have fan (p : Ports (Fin (numbering F).size)) : Degree.orient p false=p := by obtain ⟨a,e,ne⟩ := p;cases e <;> rfl
  simp only [sourceRing,Degree.incidence,fan,Degree.getFan_list,List.length_append,List.length_map]
  rcases Degree.row_sizes F v with h|h <;> rw [h.1,h.2]

private noncomputable def numbered_unordered {D K} (F : Formula n) {R : Rotation.Map D K}
    (w : ArcWitnesses R (Degree.incidence F (fun _=>false) (fun _=>false)))
    (sphere : Sphere R) (cubic : CubicRows R.rings) : UnorderedRows R (Degree.incidence F (fun _=>false) (fun _=>false)) := by
  letI : DecidableEq D := Classical.typeDecidableEq D
  exact w.cubicRows (numberedGraph F).root sphere cubic (numbered_triples F)

/-- Once every numbered arrow has a correctly oriented dart on the final
sphere, the reverse incidence, cyclic order and binary board equivalence follow. -/
theorem board_of_surface_arrows (F : Formula n) (s : SpokeData F)
    (w : ArcWitnesses (surface s) (Degree.incidence F (fun _=>false) (fun _=>false))) :
    ∃ b, (Encoding.language (Encoding.input b) ↔ ∃ a,satisfies a F) ∧
      ∀ p : InitialFaces, ∀ h : p.standard, ∀ fixed : Bool,
        Verifier.markedLanguage p fixed (Encoding.input (p.board h b)) ↔ ∃ a,satisfies a F :=
  board_of_surface_rows F s (numbered_unordered F w (surface_sphere s) (surface_cubic s))

end DiceReduction.Plesnik.Layout
