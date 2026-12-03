import DiceReduction.GraphPatchFamily

namespace DiceReduction.Graph.Rotation
open DiceReduction.Graph

/-- Every source vertex's indicated ring is read on the map, including its
cyclic starting point. The two darts of each directed source edge must be
mates. Rows and darts are counted and all old faces are attained as
consequences of this description. -/
structure Reads {n D F} (R : Map D F) (I : Incidence (n+1)) where
  dart : SourceDart (Main n) → D
  row : Main n → List D
  rows : R.rings.Perm ((List.finRange (n+1)).map row)
  cyclic : ∀ v, ∃ pre post, row v = pre++post ∧ (sourceRing I v).map dart = post++pre
  mates : ∀ e ∈ sourceEdges I, R.mate (dart (.outgoing e.1 e.2)) = dart (.incoming e.1 e.2)

private theorem pull_walk {A B C : Type} (f g : B→C) (map : A→B) {s t xs}
    (w : SideWalk f g s (xs.map map) t) : SideWalk (fun a=>f (map a)) (fun a=>g (map a)) s xs t := by
  induction xs generalizing s with
  | nil => exact w.at_nil ▸ .empty _
  | cons x xs ih =>
    obtain ⟨rfl,tail⟩ := side_walk_cons.mp w
    exact .step _ (ih tail)

theorem ring_vertex {n} (I : Incidence n) {v a} (h : a∈sourceRing I v) :
    match a with
    | .incoming u w | .outgoing u w => I.relation u w := by
  rcases List.mem_append.mp h with inc|out
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp inc
    exact (I.arcs u v).mpr hu
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp out
    exact hw

private theorem source_dart_count {n} (I : Incidence n) :
    ((List.finRange n).flatMap (sourceRing I)).length = 2*(sourceEdges I).length := by
  let inc := fun i : Fin n => (I.incoming i).list
  let out := fun i : Fin n => (I.outgoing i).list
  have split (vs : List (Fin n)) :
      (vs.flatMap (sourceRing I)).length = (vs.flatMap inc).length + (vs.flatMap out).length := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.flatMap_cons,List.length_append,sourceRing,List.length_map,ih,inc,out]; omega
  have incoming (vs : List (Fin n)) : (vs.flatMap inc).length =
      vs.length + (vs.filter (fun j => (I.fan.far j).isSome)).length := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,ih]
      cases h : (I.incoming v).extra <;> simp [inc,Ports.list,Incidence.fan,h] <;> omega
  have outgoing (vs : List (Fin n)) :
      (vs.flatMap (fun i => (I.outgoing i).list.map (fun j => (i,j)))).length = (vs.flatMap out).length := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.flatMap_cons,List.length_append,List.length_map,ih,out]
  have eo : (sourceEdges I).length = ((List.finRange n).flatMap out).length := outgoing _
  have ei : (sourceEdges I).length = ((List.finRange n).flatMap inc).length := by
    rw [source_edge_count,arrow_count I.small I.fan,incoming]
    simp [doubles]
  rw [split,←ei,←eo]; omega

def Reads.dcel {n D F} {R : Map D F} {I : Incidence (n+1)} (embedding : Sphere R)
    (read : Reads R I) : SourceDCEL I F where
  face d := R.face (read.dart d)
  faces := R.faces
  unique := embedding.unique
  cycles v := by
    obtain ⟨pre,post,row,around⟩ := read.cyclic v
    have valid := embedding.cycles (read.row v) (read.rows.mem_iff.mpr (List.mem_map.mpr ⟨_,fin_present v,rfl⟩))
    rw [row] at valid
    have rotated := valid.rotate
    rw [←around] at rotated
    obtain ⟨t,w⟩ := rotated
    have pull : SideCycle (fun d => R.face (read.dart d)) (fun d => R.face (R.mate (read.dart d))) (sourceRing I v) :=
      ⟨t,pull_walk _ _ _ w⟩
    have equiv {d} (h : d∈sourceRing I v) :
        R.face (read.dart d.mate) = R.face (R.mate (read.dart d)) := by
      have edge := ring_vertex I h
      cases d with
      | outgoing u v =>
        exact congrArg R.face (read.mates (u,v) ((source_edge_mem I u v).mpr edge)).symm
      | incoming u v =>
        have first := read.mates (u,v) ((source_edge_mem I u v).mpr edge)
        exact congrArg R.face (first ▸ (embedding.inverse (read.dart (.outgoing u v))).symm)
    simpa using map_cycle id id pull (f':=fun d => R.face (read.dart d))
      (g':=fun d => R.face (read.dart d.mate)) (fun _ _ => rfl) (fun _ h => equiv h)
  labels _ _ := ⟨embedding.listed _,embedding.listed _⟩
  attained f hf := by
    obtain ⟨d,face⟩ := embedding.attained f hf
    obtain ⟨row,hr,hd⟩ := List.mem_flatten.mp (embedding.complete d)
    obtain ⟨v,_,eqv⟩ := List.mem_map.mp (read.rows.mem_iff.mp hr)
    obtain ⟨a,b,ring,cycle⟩ := read.cyclic v
    rw [←eqv,ring,List.mem_append] at hd
    have found : d∈(sourceRing I v).map read.dart := by rw [cycle,List.mem_append]; exact hd.symm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp found
    have edge := ring_vertex I hp
    cases p with
    | outgoing u w => exact ⟨_,(source_edge_mem I u w).mpr edge,Or.inl face⟩
    | incoming u w => exact ⟨_,(source_edge_mem I u w).mpr edge,Or.inr face⟩
  euler := by
    have v := read.rows.length_eq
    simp only [List.length_map,List.length_finRange] at v
    have rowSize (v) : (read.row v).length = (sourceRing I v).length := by
      obtain ⟨a,b,hr,hc⟩ := read.cyclic v
      have hs := congrArg List.length hc
      simp only [List.length_map,List.length_append] at hs
      rw [hr,List.length_append]; omega
    have sz (vs : List (Main n)) : (vs.map read.row).flatten.length = (vs.flatMap (sourceRing I)).length := by
      induction vs with | nil => rfl | cons w ws ih => simp only [List.map_cons,List.flatten_cons,
        List.flatMap_cons,List.length_append,ih,rowSize]
    have d := read.rows.flatten.length_eq
    rw [sz,source_dart_count] at d
    have e := embedding.euler
    omega

end DiceReduction.Graph.Rotation