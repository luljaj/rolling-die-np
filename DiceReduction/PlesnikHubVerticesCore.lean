import DiceReduction.PlesnikProgramChains
import DiceReduction.PlesnikDiskEdges
import DiceReduction.PlesnikNumbering
import DiceReduction.PlesnikMirror

namespace DiceReduction.Plesnik.PortGraphs
open SlotGraph DiskData

/-!
# Hub Template Vertex Bijection, Local Disk Edges, and Global Program Vertex Naming

This module establishes the core template-to-disk and program-level vertex/edge bridges:
1. Verified computable bijection between physical hub disk row indices (`Fin 8` for `.single`,
   `Fin 56` for `.crossing`) and `IsInternal` vertices of `templateExpansion op`, mediated by
   the vertex enumerations `singleList` / `crossList`.
2. Exact bidirectional agreement between template graph edges `(templateExpansion op).graph.adj`
   (both internal-to-internal and boundary entry/exit ports) and physical disk rows/mates of
   `singleDisk` / `crossDisk` (`PlesnikDiskEdges`, `PlesnikPatchFaces`).
3. Full bidirectional preservation of template internal edges under `stepPortMap` in
   `(patchProgram g loc ops).graph`, plus complete classification of all outgoing edges from
   any installed hub row vertex.
4. A pure, constructive bijection between `ProgramVertex W ops` (combining old base vertices `W`
   with installed hub row coordinates `(k, r)`) and `(patchProgram g loc ops).Vertex`.
-/

/-! ### List indexing and `Nodup` helpers -/

private theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp [List.finRange]; omega

private theorem getElem_idxOf_mem [DecidableEq α] {xs : List α} {a : α} (mem : a ∈ xs) :
    xs[xs.idxOf a]'(List.idxOf_lt_length mem) = a := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : x = a
    · subst eq; simp
    · have rest : a ∈ xs := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      have hne : (x == a) = false := beq_eq_false_iff_ne.mpr eq
      simpa [List.idxOf_cons, hne] using ih rest

private theorem idxOf_getElem_nodup [DecidableEq α] {xs : List α} (nd : xs.Nodup)
    (i : Nat) (hi : i < xs.length) : xs.idxOf xs[i] = i := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    cases i with
    | zero => simp
    | succ k =>
      have hk : k < xs.length := Nat.lt_of_succ_lt_succ hi
      have ne : x ≠ xs[k] := fun eq => fresh (eq ▸ List.getElem_mem hk)
      have hne : (x == xs[k]) = false := beq_eq_false_iff_ne.mpr ne
      simpa [List.idxOf_cons, hne] using ih tail k hk

private theorem nodup_flatten_row_eq {xss : List (List α)} (nd : xss.flatten.Nodup)
    {i j : Nat} (hi : i < xss.length) (hj : j < xss.length) {x : α}
    (m₁ : x ∈ xss[i]) (m₂ : x ∈ xss[j]) : i = j := by
  induction xss generalizing i j with
  | nil => cases hi
  | cons row rows ih =>
    simp only [List.flatten_cons, List.Nodup, List.pairwise_append] at nd
    obtain ⟨_, tail, disj⟩ := nd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ k =>
        have hk : k < rows.length := Nat.lt_of_succ_lt_succ hj
        have mem : x ∈ rows.flatten := List.mem_flatten.mpr ⟨rows[k], List.getElem_mem hk, m₂⟩
        exact False.elim (disj x m₁ x mem rfl)
    | succ k =>
      cases j with
      | zero =>
        have hk : k < rows.length := Nat.lt_of_succ_lt_succ hi
        have mem : x ∈ rows.flatten := List.mem_flatten.mpr ⟨rows[k], List.getElem_mem hk, m₁⟩
        exact False.elim (disj x m₂ x mem rfl)
      | succ m =>
        exact congrArg Nat.succ (ih tail (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) m₁ m₂)

private theorem extend_length (xs : List A) (ys : List B) :
    (extend xs ys).length = xs.length + ys.length := by
  simp [extend]

private theorem extend_nodup {xs : List A} {ys : List B} (hx : xs.Nodup) (hy : ys.Nodup) :
    (extend xs ys).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨hx.map _ (fun _ _ ne eqv => ne (Sum.inl.inj eqv)),
    hy.map _ (fun _ _ ne eqv => ne (Sum.inr.inj eqv)), ?_⟩
  intro a ha b hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
  simp

private theorem expandedList_length (xs : List A) (k : Nat) :
    (expandedList xs k).length = xs.length + 8 * k := by
  induction k generalizing A with
  | zero => simp [expandedList]
  | succ k ih =>
    simp only [expandedList, ih, extend_length, List.length_finRange]
    omega

private theorem expandedList_nodup {xs : List A} (hx : xs.Nodup) (k : Nat) :
    (expandedList xs k).Nodup := by
  induction k generalizing A with
  | zero => exact hx
  | succ k ih => exact ih (extend_nodup hx (finRange_nodup 8))

private theorem extend_getElem_left {xs : List A} {ys : List B} {i : Nat} (hi : i < xs.length) :
    (extend xs ys)[i]'(by rw [extend_length]; omega) = Sum.inl xs[i] := by
  unfold extend
  rw [List.getElem_append_left (by simpa using hi), List.getElem_map]

private theorem expandedList_getElem_left {xs : List A} (k : Nat) {i : Nat} (hi : i < xs.length) :
    (expandedList xs k)[i]'(by rw [expandedList_length]; omega) = oldVertex k xs[i] := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    have hlt : i < (extend xs (List.finRange 8)).length := by rw [extend_length]; omega
    have step := ih (xs := extend xs (List.finRange 8)) hlt
    rw [extend_getElem_left hi] at step
    exact step

theorem singleList_length : singleList.length = 12 := rfl

theorem crossList_length : crossList.length = 64 := rfl

theorem singleList_nodup : singleList.Nodup :=
  extend_nodup (finRange_nodup 4) (finRange_nodup 8)

theorem crossList_nodup : crossList.Nodup := by
  apply expandedList_nodup
  apply extend_nodup
  · exact extend_nodup (finRange_nodup 8) (finRange_nodup 8)
  · exact (by decide : ((List.finRange 4).flatMap fun i => [(i, false), (i, true)]).Nodup)

theorem singleList_getElem_original (i : Fin 4) :
    singleList[i.val]'(by rw [singleList_length]; exact Nat.lt_trans i.isLt (by decide)) = Sum.inl i := by
  have hi : i.val < (List.finRange 4).length := by simp
  simpa [singleList] using extend_getElem_left (ys := List.finRange 8) hi

theorem crossList_getElem_original (i : Fin 8) :
    crossList[i.val]'(by rw [crossList_length]; exact Nat.lt_trans i.isLt (by decide)) = crossedOld i := by
  have h1 : i.val < (List.finRange 8).length := by simp
  have h2 : i.val < (extend (List.finRange 8) (List.finRange 8)).length := by
    rw [extend_length]; simp; omega
  have h3 : i.val < coreList.length := by
    change i.val < (extend (extend (List.finRange 8) (List.finRange 8)) _).length
    rw [extend_length]; omega
  have hc : coreList[i.val]'h3 = Sum.inl (Sum.inl i) := by
    have e1 := extend_getElem_left (xs := extend (List.finRange 8) (List.finRange 8))
      (ys := (List.finRange 4).flatMap fun j => [(j, false), (j, true)]) h2
    have e2 := extend_getElem_left (xs := List.finRange 8) (ys := List.finRange 8) h1
    simpa [coreList, e2] using e1
  have step := expandedList_getElem_left (xs := coreList) 5 h3
  rw [hc] at step
  exact step

/-! ### Template enumeration and internal-vertex bijection -/

/-- Number of physical disk rows (and internal vertices) for a patch operation. -/
def rowCount : Patch V → Nat
  | .single _ => 8
  | .crossing _ _ => 56

/-- Number of internal edges of the physical disk for a patch operation. -/
def edgeCount : Patch V → Nat
  | .single _ => 10
  | .crossing _ _ => 80

/-- Number of interior faces of the physical disk for a patch operation. -/
def faceCount : Patch V → Nat
  | .single _ => 3
  | .crossing _ _ => 25

theorem rowCount_eq_added (op : Patch V) : rowCount op = Numbering.added op := by
  cases op <;> rfl

/-- The canonical complete vertex enumeration of `templateExpansion op`. -/
def templateList : (op : Patch V) → List (templateExpansion op).Vertex
  | .single _ => singleList
  | .crossing _ _ => crossList

theorem templateList_length (op : Patch V) :
    (templateList op).length = 2 * slotCount op + 2 + rowCount op := by
  cases op <;> rfl

theorem templateList_nodup (op : Patch V) : (templateList op).Nodup := by
  cases op with
  | single _ => exact singleList_nodup
  | crossing _ _ => exact crossList_nodup

theorem templateList_complete (op : Patch V) (x : (templateExpansion op).Vertex) :
    x ∈ templateList op := by
  cases op with
  | single _ => exact single_all x
  | crossing _ _ => exact cross_all x

private def templateDecEq (op : Patch V) : DecidableEq (templateExpansion op).Vertex :=
  (templateExpansion op).decEq

theorem templateList_getElem_original (op : Patch V) (i : TemplateBase op) :
    (templateList op)[i.val]'(by rw [templateList_length]; have := i.isLt; omega) =
      (templateExpansion op).original i := by
  cases op with
  | single _ => exact singleList_getElem_original i
  | crossing _ _ => exact crossList_getElem_original i

theorem templateList_idxOf_getElem (op : Patch V) (i : Nat) (hi : i < (templateList op).length) :
    letI := templateDecEq op
    (templateList op).idxOf (templateList op)[i] = i := by
  letI := templateDecEq op
  exact idxOf_getElem_nodup (templateList_nodup op) i hi

theorem templateList_getElem_idxOf (op : Patch V) (x : (templateExpansion op).Vertex) :
    letI := templateDecEq op
    (templateList op)[(templateList op).idxOf x]'(List.idxOf_lt_length (templateList_complete op x)) = x := by
  letI := templateDecEq op
  exact getElem_idxOf_mem (templateList_complete op x)

theorem templateList_idxOf_original (op : Patch V) (i : TemplateBase op) :
    letI := templateDecEq op
    (templateList op).idxOf ((templateExpansion op).original i) = i.val := by
  letI := templateDecEq op
  have hi : i.val < (templateList op).length := by
    rw [templateList_length]; have := i.isLt; omega
  rw [← templateList_getElem_original op i]
  exact templateList_idxOf_getElem op i.val hi

theorem isInternal_iff_idxOf_ge (op : Patch V) (x : (templateExpansion op).Vertex) :
    letI := templateDecEq op
    IsInternal op x ↔ 2 * slotCount op + 2 ≤ (templateList op).idxOf x := by
  letI := templateDecEq op
  constructor
  · intro hx
    by_cases hlt : (templateList op).idxOf x < 2 * slotCount op + 2
    · let k : TemplateBase op := ⟨(templateList op).idxOf x, hlt⟩
      have eq1 := templateList_getElem_original op k
      have eq2 := templateList_getElem_idxOf op x
      exact False.elim (hx k (eq2.symm.trans eq1))
    · exact Nat.le_of_not_lt hlt
  · intro hge k eqv
    subst eqv
    rw [templateList_idxOf_original op k] at hge
    exact absurd k.isLt (Nat.not_lt.mpr hge)

/-- The `IsInternal` vertex of `templateExpansion op` corresponding to physical disk row `r`. -/
def templateVertex (op : Patch V) (r : Fin (rowCount op)) : (templateExpansion op).Vertex :=
  (templateList op)[2 * slotCount op + 2 + r.val]'(by
    rw [templateList_length]; exact Nat.add_lt_add_left r.isLt _)

theorem templateList_idxOf_templateVertex (op : Patch V) (r : Fin (rowCount op)) :
    letI := templateDecEq op
    (templateList op).idxOf (templateVertex op r) = 2 * slotCount op + 2 + r.val := by
  letI := templateDecEq op
  exact templateList_idxOf_getElem op (2 * slotCount op + 2 + r.val)
    (by rw [templateList_length]; exact Nat.add_lt_add_left r.isLt _)

theorem templateVertex_internal (op : Patch V) (r : Fin (rowCount op)) :
    IsInternal op (templateVertex op r) := by
  letI := templateDecEq op
  rw [isInternal_iff_idxOf_ge op (templateVertex op r), templateList_idxOf_templateVertex op r]
  omega

/-- Inverse map from an `IsInternal` vertex of `templateExpansion op` to its physical disk row index. -/
def templateToRow (op : Patch V) (x : (templateExpansion op).Vertex) (hx : IsInternal op x) :
    Fin (rowCount op) :=
  letI := templateDecEq op
  ⟨(templateList op).idxOf x - (2 * slotCount op + 2), by
    have hlt := List.idxOf_lt_length (templateList_complete op x)
    rw [templateList_length] at hlt
    have hge := (isInternal_iff_idxOf_ge op x).mp hx
    omega⟩

theorem templateToRow_templateVertex (op : Patch V) (r : Fin (rowCount op)) :
    templateToRow op (templateVertex op r) (templateVertex_internal op r) = r := by
  apply Fin.ext
  letI := templateDecEq op
  change (templateList op).idxOf (templateVertex op r) - (2 * slotCount op + 2) = r.val
  rw [templateList_idxOf_templateVertex op r]
  omega

theorem templateVertex_templateToRow (op : Patch V) {x : (templateExpansion op).Vertex}
    (hx : IsInternal op x) :
    templateVertex op (templateToRow op x hx) = x := by
  letI := templateDecEq op
  have hge := (isInternal_iff_idxOf_ge op x).mp hx
  have idxEq : 2 * slotCount op + 2 + (templateToRow op x hx).val = (templateList op).idxOf x := by
    change 2 * slotCount op + 2 + ((templateList op).idxOf x - (2 * slotCount op + 2)) = _
    omega
  unfold templateVertex
  simpa only [idxEq] using templateList_getElem_idxOf op x

theorem templateVertex_injective (op : Patch V) {r₁ r₂ : Fin (rowCount op)}
    (eqv : templateVertex op r₁ = templateVertex op r₂) : r₁ = r₂ := by
  letI := templateDecEq op
  have h := congrArg (fun x => (templateList op).idxOf x) eqv
  dsimp only at h
  rw [templateList_idxOf_templateVertex op r₁, templateList_idxOf_templateVertex op r₂] at h
  exact Fin.ext (by omega)

theorem templateVertex_surjective (op : Patch V) {x : (templateExpansion op).Vertex}
    (hx : IsInternal op x) : ∃ r : Fin (rowCount op), templateVertex op r = x :=
  ⟨templateToRow op x hx, templateVertex_templateToRow op hx⟩

theorem template_vertex_dichotomy (op : Patch V) (x : (templateExpansion op).Vertex) :
    (∃ k : TemplateBase op, x = (templateExpansion op).original k) ∨
    (∃ r : Fin (rowCount op), x = templateVertex op r) := by
  letI := templateDecEq op
  by_cases hlt : (templateList op).idxOf x < 2 * slotCount op + 2
  · let k : TemplateBase op := ⟨(templateList op).idxOf x, hlt⟩
    exact Or.inl ⟨k, (templateList_getElem_idxOf op x).symm.trans (templateList_getElem_original op k)⟩
  · have hx : IsInternal op x := (isInternal_iff_idxOf_ge op x).mpr (Nat.le_of_not_lt hlt)
    exact Or.inr ⟨templateToRow op x hx, (templateVertex_templateToRow op hx).symm⟩

/-! ### Agreement between `arcs` and `SlotGraph.adj` -/

private theorem mem_edges_iff (xs : List (List Nat)) (u v : Nat) :
    (u, v) ∈ DiskData.edges xs ↔ ∃ (hu : u < xs.length), v ∈ xs[u] := by
  unfold DiskData.edges
  constructor
  · intro h
    obtain ⟨⟨row, i⟩, hmem, hmap⟩ := List.mem_flatMap.mp h
    obtain ⟨w, hw, eqv⟩ := List.mem_map.mp hmap
    have hi : i = u := congrArg Prod.fst eqv
    have hv : w = v := congrArg Prod.snd eqv
    subst hi; subst hv
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    simp only [List.length_zipIdx] at hj
    simp only [List.getElem_zipIdx, Nat.zero_add] at hget
    have hrow : row = xs[j] := congrArg Prod.fst hget.symm
    have hju : j = i := congrArg Prod.snd hget
    subst hju; subst hrow
    exact ⟨hj, hw⟩
  · rintro ⟨hu, hv⟩
    apply List.mem_flatMap.mpr
    refine ⟨(xs[u], u), ?_, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
    have hlen : u < xs.zipIdx.length := by simpa using hu
    have hget : xs.zipIdx[u]'hlen = (xs[u], u) := by simp
    exact hget ▸ List.getElem_mem hlen

theorem mem_edges_arcs_iff [DecidableEq V] (g : SlotGraph V) (vs : List V)
    (nd : vs.Nodup) (all : ∀ v, v ∈ vs) (u v : Nat) :
    (u, v) ∈ DiskData.edges (arcs g vs) ↔
      ∃ (hu : u < vs.length) (hv : v < vs.length), g.adj vs[u] vs[v] := by
  rw [mem_edges_iff]
  constructor
  · rintro ⟨hu, hmem⟩
    have hu' : u < vs.length := by simpa [arcs] using hu
    simp only [arcs, List.getElem_map] at hmem
    obtain ⟨b, hb, hidx⟩ := List.mem_map.mp hmem
    have hen : g.enabled vs[u] b = true := (List.mem_filter.mp hb).2
    have hv : v < vs.length := hidx ▸ List.idxOf_lt_length (all (g.dest vs[u] b))
    refine ⟨hu', hv, b, hen, ?_⟩
    have hget := getElem_idxOf_mem (all (g.dest vs[u] b))
    simpa only [hidx] using hget.symm
  · rintro ⟨hu, hv, b, hen, hdest⟩
    refine ⟨by simpa [arcs] using hu, ?_⟩
    simp only [arcs, List.getElem_map]
    apply List.mem_map.mpr
    refine ⟨b, List.mem_filter.mpr ⟨by cases b <;> simp, hen⟩, ?_⟩
    rw [hdest]
    exact idxOf_getElem_nodup nd v hv

theorem adj_iff_mem_edges_arcs [DecidableEq V] (g : SlotGraph V) (vs : List V)
    (nd : vs.Nodup) (all : ∀ v, v ∈ vs) (x y : V) :
    g.adj x y ↔ (vs.idxOf x, vs.idxOf y) ∈ DiskData.edges (arcs g vs) := by
  rw [mem_edges_arcs_iff g vs nd all]
  constructor
  · intro h
    refine ⟨List.idxOf_lt_length (all x), List.idxOf_lt_length (all y), ?_⟩
    simpa only [getElem_idxOf_mem (all x), getElem_idxOf_mem (all y)] using h
  · rintro ⟨_, _, h⟩
    simpa only [getElem_idxOf_mem (all x), getElem_idxOf_mem (all y)] using h

/-! ### Physical `DiskData` ownership and uniqueness -/

theorem disk_rows_flatten_nodup {k e f : Nat} (t : DiskData k e f)
    (hFills : Graph.Rotation.Fills t.patch (List.finRange k)) :
    t.patch.rows.flatten.Nodup :=
  hFills.layout.symm.nodup (Graph.Rotation.sum_nodup (finRange_nodup k) hFills.uniqueDarts)

theorem disk_atRow_ge {k e f : Nat} (t : DiskData k e f) (d : Nat) :
    k ≤ t.atRow d :=
  Nat.le_add_right _ _

theorem disk_atRow_sub_lt {k e f : Nat} (t : DiskData k e f) (hOwns : t.OwnsDarts)
    (d : Fin (k + 2 * e)) : t.atRow d.val - k < t.patch.rows.length := by
  have mem := hOwns d
  cases h : t.patch.rows[t.atRow d.val - k]? with
  | none => simp [h] at mem
  | some row => exact (List.getElem?_eq_some_iff.mp h).1

theorem disk_atRow_mem {k e f : Nat} (t : DiskData k e f) (hOwns : t.OwnsDarts)
    (d : Fin (k + 2 * e)) :
    decodeDart d ∈ t.patch.rows[t.atRow d.val - k]'(disk_atRow_sub_lt t hOwns d) := by
  have mem := hOwns d
  have hlt := disk_atRow_sub_lt t hOwns d
  simpa [List.getElem?_eq_getElem hlt] using mem

theorem disk_mem_row_iff {k e f : Nat} (t : DiskData k e f)
    (hFills : Graph.Rotation.Fills t.patch (List.finRange k)) (hOwns : t.OwnsDarts)
    (d : Fin (k + 2 * e)) (r : Fin t.patch.rows.length) :
    decodeDart d ∈ t.patch.rows[r.val] ↔ r.val = t.atRow d.val - k := by
  constructor
  · intro mem
    exact nodup_flatten_row_eq (disk_rows_flatten_nodup t hFills)
      r.isLt (disk_atRow_sub_lt t hOwns d) mem (disk_atRow_mem t hOwns d)
  · intro eqv
    simpa only [eqv] using disk_atRow_mem t hOwns d

private def portCode {k e : Nat} (p : Fin k) : Fin (k + 2 * e) :=
  ⟨p.val, by omega⟩

private def outCode {k e : Nat} (j : Fin e) : Fin (k + 2 * e) :=
  ⟨k + 2 * j.val, by omega⟩

private def inCode {k e : Nat} (j : Fin e) : Fin (k + 2 * e) :=
  ⟨k + 2 * j.val + 1, by omega⟩

private theorem decodeDart_portCode {k e : Nat} (p : Fin k) :
    decodeDart (portCode (e := e) p) = Sum.inl p := by
  simp [decodeDart, portCode, p.isLt]

private theorem decodeDart_outCode {k e : Nat} (j : Fin e) :
    decodeDart (outCode (k := k) j) = Sum.inr (j, false) := by
  have hnot : ¬ (k + 2 * j.val < k) := by omega
  have hdiv : (k + 2 * j.val - k) / 2 = j.val := by omega
  have hmod : ((k + 2 * j.val - k) % 2 == 1) = false := by
    have : (k + 2 * j.val - k) % 2 = 0 := by omega
    simp [this]
  simp [decodeDart, outCode, hnot, hdiv, hmod]

private theorem decodeDart_inCode {k e : Nat} (j : Fin e) :
    decodeDart (inCode (k := k) j) = Sum.inr (j, true) := by
  have hnot : ¬ (k + 2 * j.val + 1 < k) := by omega
  have hdiv : (k + 2 * j.val + 1 - k) / 2 = j.val := by omega
  have hmod : ((k + 2 * j.val + 1 - k) % 2 == 1) = true := by
    have : (k + 2 * j.val + 1 - k) % 2 = 1 := by omega
    simp [this]
  simp [decodeDart, inCode, hnot, hdiv, hmod]

/-! ### Unified `opDisk` for single and crossing patch operations -/

/-- The certified physical disk (`singleDisk` or `crossDisk`) attached to a patch operation. -/
def opDisk : (op : Patch V) → DiskData (2 * slotCount op + 2) (edgeCount op) (faceCount op)
  | .single _ => singleDisk
  | .crossing _ _ => crossDisk

theorem opDisk_rows_length (op : Patch V) :
    (opDisk op).patch.rows.length = rowCount op := by
  cases op <;> rfl

theorem opDisk_fills (op : Patch V) :
    Graph.Rotation.Fills (opDisk op).patch (List.finRange (2 * slotCount op + 2)) := by
  cases op with
  | single _ => exact single_disk_fills
  | crossing _ _ => exact cross_disk_fills

theorem opDisk_owners (op : Patch V) : (opDisk op).OwnsDarts := by
  cases op with
  | single _ => exact single_owners
  | crossing _ _ => exact cross_owners

theorem opDisk_digraph (op : Patch V) :
    letI := templateDecEq op
    (opDisk op).directed.Perm (DiskData.edges (arcs (templateExpansion op).graph (templateList op))) := by
  cases op with
  | single _ => exact single_disk_digraph
  | crossing _ _ => exact cross_disk_digraph

theorem opDisk_arrow (op : Patch V) {uv : Nat × Nat}
    (h : letI := templateDecEq op; uv ∈ DiskData.edges (arcs (templateExpansion op).graph (templateList op))) :
    ∃ id : EdgeId (2 * slotCount op + 2) (edgeCount op),
      (opDisk op).endpoints (fun i => i % 2 == 0) id = uv ∧
      ∀ j, (opDisk op).endpoints (fun i => i % 2 == 0) j = uv → j = id := by
  cases op with
  | single _ => exact single_arrow h
  | crossing _ _ => exact cross_arrow h

/-- Physical row index owning boundary port dart `p : TemplateBase op`. -/
def opDisk_portRow (op : Patch V) (p : TemplateBase op) : Fin (rowCount op) :=
  ⟨(opDisk op).atRow p.val - (2 * slotCount op + 2), by
    rw [← opDisk_rows_length op]
    exact disk_atRow_sub_lt (opDisk op) (opDisk_owners op) (portCode p)⟩

/-- Physical row index owning outgoing internal dart `(j, false)` of edge `j`. -/
def opDisk_srcRow (op : Patch V) (j : Fin (edgeCount op)) : Fin (rowCount op) :=
  ⟨(opDisk op).atRow (2 * slotCount op + 2 + 2 * j.val) - (2 * slotCount op + 2), by
    rw [← opDisk_rows_length op]
    exact disk_atRow_sub_lt (opDisk op) (opDisk_owners op) (outCode j)⟩

/-- Physical row index owning incoming internal dart `(j, true)` (mate of `(j, false)`). -/
def opDisk_dstRow (op : Patch V) (j : Fin (edgeCount op)) : Fin (rowCount op) :=
  ⟨(opDisk op).atRow (2 * slotCount op + 2 + 2 * j.val + 1) - (2 * slotCount op + 2), by
    rw [← opDisk_rows_length op]
    exact disk_atRow_sub_lt (opDisk op) (opDisk_owners op) (inCode j)⟩

theorem opDisk_atRow_port (op : Patch V) (p : TemplateBase op) :
    (opDisk op).atRow p.val = 2 * slotCount op + 2 + (opDisk_portRow op p).val := by
  have hge := disk_atRow_ge (opDisk op) p.val
  change _ = 2 * slotCount op + 2 + ((opDisk op).atRow p.val - (2 * slotCount op + 2))
  omega

theorem opDisk_atRow_src (op : Patch V) (j : Fin (edgeCount op)) :
    (opDisk op).atRow (2 * slotCount op + 2 + 2 * j.val) =
      2 * slotCount op + 2 + (opDisk_srcRow op j).val := by
  have hge := disk_atRow_ge (opDisk op) (2 * slotCount op + 2 + 2 * j.val)
  change _ = 2 * slotCount op + 2 + ((opDisk op).atRow _ - (2 * slotCount op + 2))
  omega

theorem opDisk_atRow_dst (op : Patch V) (j : Fin (edgeCount op)) :
    (opDisk op).atRow (2 * slotCount op + 2 + 2 * j.val + 1) =
      2 * slotCount op + 2 + (opDisk_dstRow op j).val := by
  have hge := disk_atRow_ge (opDisk op) (2 * slotCount op + 2 + 2 * j.val + 1)
  change _ = 2 * slotCount op + 2 + ((opDisk op).atRow _ - (2 * slotCount op + 2))
  omega

theorem opDisk_port_mem_row_iff (op : Patch V) (p : TemplateBase op) (r : Fin (rowCount op)) :
    Sum.inl p ∈ (opDisk op).patch.rows[r.val]'(by rw [opDisk_rows_length]; exact r.isLt) ↔
      r = opDisk_portRow op p := by
  have h := disk_mem_row_iff (opDisk op) (opDisk_fills op) (opDisk_owners op)
    (portCode p) (r.cast (opDisk_rows_length op).symm)
  rw [decodeDart_portCode] at h
  exact h.trans ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩

theorem opDisk_out_mem_row_iff (op : Patch V) (j : Fin (edgeCount op)) (r : Fin (rowCount op)) :
    Sum.inr (j, false) ∈ (opDisk op).patch.rows[r.val]'(by rw [opDisk_rows_length]; exact r.isLt) ↔
      r = opDisk_srcRow op j := by
  have h := disk_mem_row_iff (opDisk op) (opDisk_fills op) (opDisk_owners op)
    (outCode j) (r.cast (opDisk_rows_length op).symm)
  rw [decodeDart_outCode] at h
  exact h.trans ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩

theorem opDisk_in_mem_row_iff (op : Patch V) (j : Fin (edgeCount op)) (r : Fin (rowCount op)) :
    Sum.inr (j, true) ∈ (opDisk op).patch.rows[r.val]'(by rw [opDisk_rows_length]; exact r.isLt) ↔
      r = opDisk_dstRow op j := by
  have h := disk_mem_row_iff (opDisk op) (opDisk_fills op) (opDisk_owners op)
    (inCode j) (r.cast (opDisk_rows_length op).symm)
  rw [decodeDart_inCode] at h
  exact h.trans ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩

theorem opDisk_srcRow_mem (op : Patch V) (j : Fin (edgeCount op)) :
    Sum.inr (j, false) ∈
      (opDisk op).patch.rows[(opDisk_srcRow op j).val]'(by rw [opDisk_rows_length]; exact (opDisk_srcRow op j).isLt) :=
  (opDisk_out_mem_row_iff op j (opDisk_srcRow op j)).mpr rfl

theorem opDisk_dstRow_mem (op : Patch V) (j : Fin (edgeCount op)) :
    Sum.inr (j, true) ∈
      (opDisk op).patch.rows[(opDisk_dstRow op j).val]'(by rw [opDisk_rows_length]; exact (opDisk_dstRow op j).isLt) :=
  (opDisk_in_mem_row_iff op j (opDisk_dstRow op j)).mpr rfl

theorem opDisk_portRow_mem (op : Patch V) (p : TemplateBase op) :
    Sum.inl p ∈
      (opDisk op).patch.rows[(opDisk_portRow op p).val]'(by rw [opDisk_rows_length]; exact (opDisk_portRow op p).isLt) :=
  (opDisk_port_mem_row_iff op p (opDisk_portRow op p)).mpr rfl

/-! ### Exact agreement between template edges and physical disk edges -/

theorem opDisk_internal_edge_adj (op : Patch V) (j : Fin (edgeCount op)) :
    (templateExpansion op).graph.adj
      (templateVertex op (opDisk_srcRow op j))
      (templateVertex op (opDisk_dstRow op j)) := by
  letI := templateDecEq op
  rw [adj_iff_mem_edges_arcs (templateExpansion op).graph (templateList op)
    (templateList_nodup op) (templateList_complete op)]
  rw [templateList_idxOf_templateVertex op (opDisk_srcRow op j),
      templateList_idxOf_templateVertex op (opDisk_dstRow op j)]
  apply (opDisk_digraph op).mem_iff.mp
  change _ ∈ (opDisk op).directedWith (fun i => i % 2 == 0)
  rw [← all_endpoints]
  apply List.mem_map.mpr
  refine ⟨.inr j, edgeIds_complete (.inr j), ?_⟩
  simp only [DiskData.endpoints, opDisk_atRow_src op j, opDisk_atRow_dst op j]

theorem template_internal_adj_iff (op : Patch V) (u v : Fin (rowCount op)) :
    (templateExpansion op).graph.adj (templateVertex op u) (templateVertex op v) ↔
      ∃ j : Fin (edgeCount op),
        Sum.inr (j, false) ∈ (opDisk op).patch.rows[u.val]'(by rw [opDisk_rows_length]; exact u.isLt) ∧
        Sum.inr (j, true) ∈ (opDisk op).patch.rows[v.val]'(by rw [opDisk_rows_length]; exact v.isLt) := by
  letI := templateDecEq op
  constructor
  · intro hadj
    have hmem := (adj_iff_mem_edges_arcs (templateExpansion op).graph (templateList op)
      (templateList_nodup op) (templateList_complete op) _ _).mp hadj
    rw [templateList_idxOf_templateVertex op u, templateList_idxOf_templateVertex op v] at hmem
    obtain ⟨id, hid, _⟩ := opDisk_arrow op hmem
    cases id with
    | inl p =>
      simp only [DiskData.endpoints] at hid
      split at hid
      · have hfst := congrArg Prod.fst hid
        have := p.isLt
        omega
      · have hsnd := congrArg Prod.snd hid
        have := p.isLt
        omega
    | inr j =>
      simp only [DiskData.endpoints, opDisk_atRow_src op j, opDisk_atRow_dst op j] at hid
      have hu : opDisk_srcRow op j = u := Fin.ext (by have := congrArg Prod.fst hid; omega)
      have hv : opDisk_dstRow op j = v := Fin.ext (by have := congrArg Prod.snd hid; omega)
      exact ⟨j, (opDisk_out_mem_row_iff op j u).mpr hu.symm,
        (opDisk_in_mem_row_iff op j v).mpr hv.symm⟩
  · rintro ⟨j, hu, hv⟩
    have eu := (opDisk_out_mem_row_iff op j u).mp hu
    have ev := (opDisk_in_mem_row_iff op j v).mp hv
    rw [eu, ev]
    exact opDisk_internal_edge_adj op j

theorem template_internal_edge_unique (op : Patch V) (u v : Fin (rowCount op))
    {j₁ j₂ : Fin (edgeCount op)}
    (h₁ : Sum.inr (j₁, false) ∈ (opDisk op).patch.rows[u.val]'(by rw [opDisk_rows_length]; exact u.isLt) ∧
          Sum.inr (j₁, true) ∈ (opDisk op).patch.rows[v.val]'(by rw [opDisk_rows_length]; exact v.isLt))
    (h₂ : Sum.inr (j₂, false) ∈ (opDisk op).patch.rows[u.val]'(by rw [opDisk_rows_length]; exact u.isLt) ∧
          Sum.inr (j₂, true) ∈ (opDisk op).patch.rows[v.val]'(by rw [opDisk_rows_length]; exact v.isLt)) :
    j₁ = j₂ := by
  letI := templateDecEq op
  have hadj := (template_internal_adj_iff op u v).mpr ⟨j₁, h₁⟩
  have hmem := (adj_iff_mem_edges_arcs (templateExpansion op).graph (templateList op)
    (templateList_nodup op) (templateList_complete op) _ _).mp hadj
  rw [templateList_idxOf_templateVertex op u, templateList_idxOf_templateVertex op v] at hmem
  obtain ⟨id, _, huniq⟩ := opDisk_arrow op hmem
  have e₁ : (opDisk op).endpoints (fun i => i % 2 == 0) (.inr j₁) =
      (2 * slotCount op + 2 + u.val, 2 * slotCount op + 2 + v.val) := by
    simp only [DiskData.endpoints, opDisk_atRow_src op j₁, opDisk_atRow_dst op j₁,
      ← (opDisk_out_mem_row_iff op j₁ u).mp h₁.1, ← (opDisk_in_mem_row_iff op j₁ v).mp h₁.2]
  have e₂ : (opDisk op).endpoints (fun i => i % 2 == 0) (.inr j₂) =
      (2 * slotCount op + 2 + u.val, 2 * slotCount op + 2 + v.val) := by
    simp only [DiskData.endpoints, opDisk_atRow_src op j₂, opDisk_atRow_dst op j₂,
      ← (opDisk_out_mem_row_iff op j₂ u).mp h₂.1, ← (opDisk_in_mem_row_iff op j₂ v).mp h₂.2]
  exact Sum.inr.inj ((huniq (.inr j₁) e₁).trans (huniq (.inr j₂) e₂).symm)

/-- Mirroring a patch reverses each row in place without changing dart membership in row `r`. -/
theorem opDisk_mirror_mem_iff (op : Patch V) (r : Fin (rowCount op))
    (x : TemplateBase op ⊕ (Fin (edgeCount op) × Bool)) :
    x ∈ (opDisk op).patch.mirror.rows[r.val]'(by simp [Graph.Rotation.Patch.mirror, opDisk_rows_length]) ↔
      x ∈ (opDisk op).patch.rows[r.val]'(by rw [opDisk_rows_length]; exact r.isLt) := by
  simp [Graph.Rotation.Patch.mirror]

/-! ### Boundary port rows match `entryVertex` and `exitSlot` -/

theorem templateVertex_srcPort (op : Patch V) (i : Fin (slotCount op + 1)) :
    templateVertex op (opDisk_portRow op (srcStub i)) = entryVertex op i := by
  letI := templateDecEq op
  have hmem : ((srcStub i).val, 2 * slotCount op + 2 + (opDisk_portRow op (srcStub i)).val) ∈
      DiskData.edges (arcs (templateExpansion op).graph (templateList op)) := by
    apply (opDisk_digraph op).mem_iff.mp
    change _ ∈ (opDisk op).directedWith (fun n => n % 2 == 0)
    rw [← all_endpoints]
    apply List.mem_map.mpr
    refine ⟨.inl (srcStub i), edgeIds_complete (.inl (srcStub i)), ?_⟩
    have heven : ((srcStub i).val % 2 == 0) = true := by
      change ((2 * i.val) % 2 == 0) = true
      have : (2 * i.val) % 2 = 0 := by omega
      simp [this]
    simp only [DiskData.endpoints, heven, if_true, opDisk_atRow_port op (srcStub i)]
  rw [← templateList_idxOf_original op (srcStub i),
      ← templateList_idxOf_templateVertex op (opDisk_portRow op (srcStub i))] at hmem
  have hadj := (adj_iff_mem_edges_arcs (templateExpansion op).graph (templateList op)
    (templateList_nodup op) (templateList_complete op) _ _).mpr hmem
  obtain ⟨b, hen, hdest⟩ := hadj
  have hstub : (stubs (slotCount op)).enabled (srcStub i) b = true := by
    simpa only [install_enabled] using hen
  cases b with
  | false => exact hdest.symm
  | true => simp [stubs] at hstub

theorem templateVertex_dstPort (op : Patch V) (i : Fin (slotCount op + 1)) :
    templateVertex op (opDisk_portRow op (dstStub i)) = (exitSlot op i).1 := by
  letI := templateDecEq op
  let r₀ := templateToRow op (exitSlot op i).1 (exitSlot_internal op i)
  have hr₀ : templateVertex op r₀ = (exitSlot op i).1 :=
    templateVertex_templateToRow op (exitSlot_internal op i)
  have hadj : (templateExpansion op).graph.adj
      (templateVertex op r₀) ((templateExpansion op).original (dstStub i)) := by
    rw [hr₀]
    exact ⟨(exitSlot op i).2, exitSlot_enabled op i, exitSlot_dest op i⟩
  have hmem := (adj_iff_mem_edges_arcs (templateExpansion op).graph (templateList op)
    (templateList_nodup op) (templateList_complete op) _ _).mp hadj
  rw [templateList_idxOf_templateVertex op r₀, templateList_idxOf_original op (dstStub i)] at hmem
  obtain ⟨id, hid, _⟩ := opDisk_arrow op hmem
  cases id with
  | inr j =>
    simp only [DiskData.endpoints, opDisk_atRow_dst op j] at hid
    have hsnd := congrArg Prod.snd hid
    have := (dstStub i).isLt
    omega
  | inl p =>
    simp only [DiskData.endpoints] at hid
    split at hid
    · have hsnd := congrArg Prod.snd hid
      have hge := disk_atRow_ge (opDisk op) p.val
      have := (dstStub i).isLt
      omega
    · have hp : p = dstStub i := Fin.ext (congrArg Prod.snd hid)
      subst hp
      rw [opDisk_atRow_port op (dstStub i)] at hid
      have hr : opDisk_portRow op (dstStub i) = r₀ := Fin.ext (by have := congrArg Prod.fst hid; omega)
      rw [hr]
      exact hr₀

theorem opDisk_srcPort_mem_iff (op : Patch V) (i : Fin (slotCount op + 1)) (r : Fin (rowCount op)) :
    Sum.inl (srcStub i) ∈ (opDisk op).patch.rows[r.val]'(by rw [opDisk_rows_length]; exact r.isLt) ↔
      templateVertex op r = entryVertex op i := by
  rw [opDisk_port_mem_row_iff op (srcStub i) r, ← templateVertex_srcPort op i]
  exact ⟨fun h => congrArg (templateVertex op) h, fun h => templateVertex_injective op h⟩

theorem opDisk_dstPort_mem_iff (op : Patch V) (i : Fin (slotCount op + 1)) (r : Fin (rowCount op)) :
    Sum.inl (dstStub i) ∈ (opDisk op).patch.rows[r.val]'(by rw [opDisk_rows_length]; exact r.isLt) ↔
      templateVertex op r = (exitSlot op i).1 := by
  rw [opDisk_port_mem_row_iff op (dstStub i) r, ← templateVertex_dstPort op i]
  exact ⟨fun h => congrArg (templateVertex op) h, fun h => templateVertex_injective op h⟩

theorem template_no_edge_to_srcStub (op : Patch V) (r : Fin (rowCount op))
    (i : Fin (slotCount op + 1)) :
    ¬ (templateExpansion op).graph.adj
        (templateVertex op r) ((templateExpansion op).original (srcStub i)) := by
  letI := templateDecEq op
  intro hadj
  have hmem := (adj_iff_mem_edges_arcs (templateExpansion op).graph (templateList op)
    (templateList_nodup op) (templateList_complete op) _ _).mp hadj
  rw [templateList_idxOf_templateVertex op r, templateList_idxOf_original op (srcStub i)] at hmem
  obtain ⟨id, hid, _⟩ := opDisk_arrow op hmem
  cases id with
  | inr j =>
    simp only [DiskData.endpoints] at hid
    have hsnd := congrArg Prod.snd hid
    have hge := disk_atRow_ge (opDisk op) (2 * slotCount op + 2 + 2 * j.val + 1)
    have := (srcStub i).isLt
    omega
  | inl p =>
    simp only [DiskData.endpoints] at hid
    split at hid
    · have hfst := congrArg Prod.fst hid
      have := p.isLt
      omega
    · rename_i hodd
      have hsnd := congrArg Prod.snd hid
      have heven : p.val % 2 = 0 := by
        change p.val = 2 * i.val at hsnd
        omega
      exact hodd (by simp [heven])

theorem template_edge_to_original_iff (op : Patch V) (r : Fin (rowCount op)) (q : TemplateBase op) :
    (templateExpansion op).graph.adj (templateVertex op r) ((templateExpansion op).original q) ↔
      ∃ i : Fin (slotCount op + 1), q = dstStub i ∧ templateVertex op r = (exitSlot op i).1 := by
  letI := templateDecEq op
  constructor
  · intro hadj
    have hmem := (adj_iff_mem_edges_arcs (templateExpansion op).graph (templateList op)
      (templateList_nodup op) (templateList_complete op) _ _).mp hadj
    rw [templateList_idxOf_templateVertex op r, templateList_idxOf_original op q] at hmem
    obtain ⟨id, hid, _⟩ := opDisk_arrow op hmem
    cases id with
    | inr j =>
      simp only [DiskData.endpoints] at hid
      have hsnd := congrArg Prod.snd hid
      have hge := disk_atRow_ge (opDisk op) (2 * slotCount op + 2 + 2 * j.val + 1)
      have := q.isLt
      omega
    | inl p =>
      simp only [DiskData.endpoints] at hid
      split at hid
      · have hfst := congrArg Prod.fst hid
        have := p.isLt
        omega
      · rename_i hodd
        have hqp : p = q := Fin.ext (congrArg Prod.snd hid)
        subst hqp
        have hpodd : p.val % 2 = 1 := by
          have : p.val % 2 ≠ 0 := fun h => hodd (by simp [h])
          omega
        let i : Fin (slotCount op + 1) := ⟨p.val / 2, by have := p.isLt; omega⟩
        have hdst : p = dstStub i := Fin.ext (by change p.val = 2 * (p.val / 2) + 1; omega)
        rw [hdst, opDisk_atRow_port op (dstStub i)] at hid
        have hr : r = opDisk_portRow op (dstStub i) :=
          Fin.ext (by have := congrArg Prod.fst hid; omega)
        exact ⟨i, hdst, by rw [hr, templateVertex_dstPort op i]⟩
  · rintro ⟨i, rfl, hxeq⟩
    rw [hxeq]
    exact ⟨(exitSlot op i).2, exitSlot_enabled op i, exitSlot_dest op i⟩

private theorem single_no_parallel :
    singleList.all (fun x =>
      !(single.enabled x false && single.enabled x true &&
        decide (single.dest x false = single.dest x true))) = true := by decide

set_option maxHeartbeats 400000 in
private theorem cross_no_parallel :
    crossList.all (fun x =>
      !(crossing.enabled x false && crossing.enabled x true &&
        decide (crossing.dest x false = crossing.dest x true))) = true := by decide

theorem template_slot_unique (op : Patch V) (x : (templateExpansion op).Vertex)
    {b₁ b₂ : Bool}
    (e₁ : (templateExpansion op).graph.enabled x b₁ = true)
    (e₂ : (templateExpansion op).graph.enabled x b₂ = true)
    (eqv : (templateExpansion op).graph.dest x b₁ = (templateExpansion op).graph.dest x b₂) :
    b₁ = b₂ := by
  have hno : ∀ {U : Type} [DecidableEq U] (g : SlotGraph U) (vs : List U),
      (∀ z, z ∈ vs) →
      vs.all (fun z => !(g.enabled z false && g.enabled z true && decide (g.dest z false = g.dest z true))) = true →
      ∀ z {c₁ c₂ : Bool}, g.enabled z c₁ = true → g.enabled z c₂ = true → g.dest z c₁ = g.dest z c₂ → c₁ = c₂ := by
    intro U _ g vs hall hcheck z c₁ c₂ hc₁ hc₂ heq
    have hz := List.all_eq_true.mp hcheck z (hall z)
    cases c₁ <;> cases c₂
    · rfl
    · simp [hc₁, hc₂, heq] at hz
    · simp [hc₁, hc₂, heq.symm] at hz
    · rfl
  cases op with
  | single _ => exact hno single singleList single_all single_no_parallel x e₁ e₂ eqv
  | crossing _ _ => exact hno crossing crossList cross_all cross_no_parallel x e₁ e₂ eqv

theorem template_slot_to_original_eq_exitSlot (op : Patch V) (r : Fin (rowCount op))
    (b : Bool) (q : TemplateBase op)
    (en : (templateExpansion op).graph.enabled (templateVertex op r) b = true)
    (dst : (templateExpansion op).graph.dest (templateVertex op r) b = (templateExpansion op).original q) :
    ∃ i : Fin (slotCount op + 1), q = dstStub i ∧ (templateVertex op r, b) = exitSlot op i := by
  obtain ⟨i, rfl, hxeq⟩ := (template_edge_to_original_iff op r q).mp ⟨b, en, dst⟩
  refine ⟨i, rfl, Prod.ext hxeq ?_⟩
  rw [hxeq] at en dst
  exact template_slot_unique op (exitSlot op i).1 en (exitSlot_enabled op i)
    (dst.trans (exitSlot_dest op i).symm)

/-! ### Preservation of local hub arrows under `stepPortMap` in `(patchProgram g loc ops).graph` -/

/-- The actual vertex in `(patchProgram g loc ops).Vertex` corresponding to operation `k`
and physical disk row `r`. -/
def hubGraphVertex [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    (k : Fin ops.length) (r : Fin (rowCount (ops.get k))) :
    (patchProgram g loc ops).Vertex :=
  (stepPortMap g loc ops sep k).point (templateVertex (ops.get k) r)

theorem hubGraphVertex_ne_original [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    (k : Fin ops.length) (r : Fin (rowCount (ops.get k))) (u : W) :
    hubGraphVertex g loc ops sep k r ≠ (patchProgram g loc ops).original u :=
  (stepPortMap_internal g loc ops sep k (templateVertex_internal (ops.get k) r) false).2.2.2 u

theorem hubGraphVertex_inj [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    {k₁ k₂ : Fin ops.length}
    {r₁ : Fin (rowCount (ops.get k₁))} {r₂ : Fin (rowCount (ops.get k₂))}
    (eqv : hubGraphVertex g loc ops sep k₁ r₁ = hubGraphVertex g loc ops sep k₂ r₂) :
    ∃ h : k₁ = k₂, h ▸ r₁ = r₂ := by
  obtain ⟨hk, hx⟩ := stepPortMap_internal_inj g loc ops sep k₁ k₂
    (templateVertex_internal (ops.get k₁) r₁) (templateVertex_internal (ops.get k₂) r₂) eqv
  subst hk
  exact ⟨rfl, templateVertex_injective (ops.get k₁) hx⟩

theorem stepPortMap_internal_adj [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    (k : Fin ops.length) {x y : (templateExpansion (ops.get k)).Vertex}
    (hx : IsInternal (ops.get k) x)
    (hadj : (templateExpansion (ops.get k)).graph.adj x y) :
    (patchProgram g loc ops).graph.adj
      ((stepPortMap g loc ops sep k).point x)
      ((stepPortMap g loc ops sep k).point y) := by
  obtain ⟨b, en, dst⟩ := hadj
  refine ⟨b, ?_, ?_⟩
  · exact (stepPortMap_internal_enabled g loc ops sep k hx b).trans en
  · exact (stepPortMap_internal_dest g loc ops sep k hx b).trans
      (congrArg (stepPortMap g loc ops sep k).point dst)

private theorem getLast?_mem {xs : List A} {a : A} (h : xs.getLast? = some a) : a ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp at h
      subst h
      exact List.mem_cons_self
    | cons y ys =>
      simp only [List.getLast?_cons_cons] at h
      exact List.mem_cons_of_mem x (ih h)

/-- Full bidirectional preservation of internal hub edges under `stepPortMap`. -/
theorem stepPortMap_internal_adj_iff [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    (k : Fin ops.length) (u v : Fin (rowCount (ops.get k))) :
    (patchProgram g loc ops).graph.adj
      (hubGraphVertex g loc ops sep k u)
      (hubGraphVertex g loc ops sep k v) ↔
    (templateExpansion (ops.get k)).graph.adj
      (templateVertex (ops.get k) u)
      (templateVertex (ops.get k) v) := by
  constructor
  · intro ⟨b, en, dst⟩
    have hu := templateVertex_internal (ops.get k) u
    have hv := templateVertex_internal (ops.get k) v
    have enT : (templateExpansion (ops.get k)).graph.enabled (templateVertex (ops.get k) u) b = true :=
      (stepPortMap_internal_enabled g loc ops sep k hu b).symm.trans en
    have dstEq :
        (stepPortMap g loc ops sep k).point
          ((templateExpansion (ops.get k)).graph.dest (templateVertex (ops.get k) u) b) =
        (stepPortMap g loc ops sep k).point (templateVertex (ops.get k) v) :=
      (stepPortMap_internal_dest g loc ops sep k hu b).symm.trans dst
    rcases template_vertex_dichotomy (ops.get k)
        ((templateExpansion (ops.get k)).graph.dest (templateVertex (ops.get k) u) b) with
      ⟨q, hq⟩ | ⟨w, hw⟩
    · obtain ⟨i, rfl, _⟩ := (template_edge_to_original_iff (ops.get k) u q).mp ⟨b, enT, hq⟩
      rw [hq] at dstEq
      have hstub := stepPortMap_dstStub g loc ops sep k i
      dsimp only at hstub
      rw [hstub] at dstEq
      cases hl : ((slotHits loc ops (mappedSlot loc (ops.get k) i)).filter
          (fun h => decide (h.index.val < k.val))).getLast? with
      | none =>
        rw [hl] at dstEq
        exact False.elim (hubGraphVertex_ne_original g loc ops sep k v _ dstEq.symm)
      | some h =>
        rw [hl] at dstEq
        have hmem := getLast?_mem hl
        have hlt : h.index.val < k.val := of_decide_eq_true (List.mem_filter.mp hmem).2
        obtain ⟨hk, _⟩ := stepPortMap_internal_inj g loc ops sep h.index k
          (entryVertex_internal (ops.get h.index) h.port) hv dstEq
        exact False.elim (Nat.ne_of_lt hlt (congrArg Fin.val hk))
    · rw [hw] at dstEq
      obtain ⟨_, hwu⟩ := hubGraphVertex_inj g loc ops sep dstEq
      exact ⟨b, enT, hw.trans (congrArg (templateVertex (ops.get k)) hwu)⟩
  · exact stepPortMap_internal_adj g loc ops sep k (templateVertex_internal (ops.get k) u)

/-- Direct forward preservation of every internal physical disk edge `j` into `(patchProgram g loc ops).graph`. -/
theorem program_hub_disk_edge_adj [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    (k : Fin ops.length) (j : Fin (edgeCount (ops.get k))) :
    (patchProgram g loc ops).graph.adj
      (hubGraphVertex g loc ops sep k (opDisk_srcRow (ops.get k) j))
      (hubGraphVertex g loc ops sep k (opDisk_dstRow (ops.get k) j)) :=
  (stepPortMap_internal_adj_iff g loc ops sep k _ _).mpr (opDisk_internal_edge_adj (ops.get k) j)

/-- Exact bidirectional agreement between internal hub edges in `(patchProgram g loc ops).graph`
and mated internal dart pairs `(j, false) / (j, true)` in the physical disk rows. -/
theorem program_hub_internal_adj_iff [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    (k : Fin ops.length) (u v : Fin (rowCount (ops.get k))) :
    (patchProgram g loc ops).graph.adj
      (hubGraphVertex g loc ops sep k u)
      (hubGraphVertex g loc ops sep k v) ↔
    ∃ j : Fin (edgeCount (ops.get k)),
      Sum.inr (j, false) ∈ (opDisk (ops.get k)).patch.rows[u.val]'(by rw [opDisk_rows_length]; exact u.isLt) ∧
      Sum.inr (j, true) ∈ (opDisk (ops.get k)).patch.rows[v.val]'(by rw [opDisk_rows_length]; exact v.isLt) :=
  (stepPortMap_internal_adj_iff g loc ops sep k u v).trans (template_internal_adj_iff (ops.get k) u v)

/-- Complete classification of every outgoing edge leaving a hub row vertex in `(patchProgram g loc ops).graph`:
either it is a unique internal hub disk edge `j`, or it is the unique exit edge at boundary port `dstStub i`. -/
theorem program_hub_outgoing_cases [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    (k : Fin ops.length) (r : Fin (rowCount (ops.get k))) (y : (patchProgram g loc ops).Vertex)
    (h : (patchProgram g loc ops).graph.adj (hubGraphVertex g loc ops sep k r) y) :
    (∃ j : Fin (edgeCount (ops.get k)),
      r = opDisk_srcRow (ops.get k) j ∧
      y = hubGraphVertex g loc ops sep k (opDisk_dstRow (ops.get k) j)) ∨
    (∃ i : Fin (slotCount (ops.get k) + 1),
      r = opDisk_portRow (ops.get k) (dstStub i) ∧
      y = (stepPortMap g loc ops sep k).point ((templateExpansion (ops.get k)).original (dstStub i))) := by
  obtain ⟨b, en, dst⟩ := h
  have hr := templateVertex_internal (ops.get k) r
  have enT : (templateExpansion (ops.get k)).graph.enabled (templateVertex (ops.get k) r) b = true :=
    (stepPortMap_internal_enabled g loc ops sep k hr b).symm.trans en
  have dstEq : y = (stepPortMap g loc ops sep k).point
      ((templateExpansion (ops.get k)).graph.dest (templateVertex (ops.get k) r) b) :=
    dst.symm.trans (stepPortMap_internal_dest g loc ops sep k hr b)
  rcases template_vertex_dichotomy (ops.get k)
      ((templateExpansion (ops.get k)).graph.dest (templateVertex (ops.get k) r) b) with
    ⟨q, hq⟩ | ⟨w, hw⟩
  · obtain ⟨i, rfl, hxeq⟩ := (template_edge_to_original_iff (ops.get k) r q).mp ⟨b, enT, hq⟩
    have hrp : r = opDisk_portRow (ops.get k) (dstStub i) :=
      templateVertex_injective (ops.get k) (hxeq.trans (templateVertex_dstPort (ops.get k) i).symm)
    exact Or.inr ⟨i, hrp, by rw [dstEq, hq]⟩
  · have hadjT : (templateExpansion (ops.get k)).graph.adj
        (templateVertex (ops.get k) r) (templateVertex (ops.get k) w) := ⟨b, enT, hw⟩
    obtain ⟨j, hru, hrv⟩ := (template_internal_adj_iff (ops.get k) r w).mp hadjT
    have hsrc : r = opDisk_srcRow (ops.get k) j := (opDisk_out_mem_row_iff (ops.get k) j r).mp hru
    have hdst : w = opDisk_dstRow (ops.get k) j := (opDisk_in_mem_row_iff (ops.get k) j w).mp hrv
    exact Or.inl ⟨j, hsrc, by rw [dstEq, hw, hdst]; rfl⟩

/-! ### Pure, constructive global bijection `ProgramVertex W ops ↔ (patchProgram g loc ops).Vertex` -/

/-- Pure named vertices of `patchProgram g loc ops`: either an old base vertex `u : W`
or row `row` of the `k`-th installed patch disk. -/
inductive ProgramVertex (W : Type) (ops : List (Patch V)) where
  | base (u : W)
  | hub (k : Fin ops.length) (row : Fin (rowCount (ops.get k)))

instance [DecidableEq W] {ops : List (Patch V)} : DecidableEq (ProgramVertex W ops) := by
  intro a b
  cases a with
  | base u =>
    cases b with
    | base v =>
      by_cases h : u = v
      · exact isTrue (by subst h; rfl)
      · exact isFalse (fun e => h (ProgramVertex.base.inj e))
    | hub _ _ => exact isFalse (fun e => by cases e)
  | hub k₁ r₁ =>
    cases b with
    | base _ => exact isFalse (fun e => by cases e)
    | hub k₂ r₂ =>
      by_cases hk : k₁ = k₂
      · subst hk
        by_cases hr : r₁ = r₂
        · exact isTrue (by subst hr; rfl)
        · exact isFalse (fun e => hr (eq_of_heq (ProgramVertex.hub.inj e).2))
      · exact isFalse (fun e => hk (ProgramVertex.hub.inj e).1)

/-- Map a named `ProgramVertex W ops` into `(patchProgram g loc ops).Vertex`. -/
def programVertexToGraph [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc)) :
    ProgramVertex W ops → (patchProgram g loc ops).Vertex
  | .base u => (patchProgram g loc ops).original u
  | .hub k r => hubGraphVertex g loc ops sep k r

theorem programVertexToGraph_injective [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    {a b : ProgramVertex W ops}
    (eqv : programVertexToGraph g loc ops sep a = programVertexToGraph g loc ops sep b) :
    a = b := by
  cases a with
  | base u =>
    cases b with
    | base v => exact congrArg ProgramVertex.base ((patchProgram g loc ops).injective eqv)
    | hub k r => exact False.elim (hubGraphVertex_ne_original g loc ops sep k r u eqv.symm)
  | hub k₁ r₁ =>
    cases b with
    | base u => exact False.elim (hubGraphVertex_ne_original g loc ops sep k₁ r₁ u eqv)
    | hub k₂ r₂ =>
      obtain ⟨hk, hr⟩ := hubGraphVertex_inj g loc ops sep eqv
      subst hk; subst hr; rfl

private theorem oldVertex_inj' (n : Nat) {u v : X} (h : oldVertex n u = oldVertex n v) : u = v := by
  match n with
  | 0 => exact h
  | k + 1 => exact Sum.inl.inj (oldVertex_inj' k h)

private theorem iterMap_old_point' (M : PortMap X Y) (k : Nat) (x : X) :
    (iterMap M k).point (oldVertex k x) = oldVertex k (M.point x) := by
  match k with
  | 0 => rfl
  | k + 1 => exact iterMap_old_point' (extendMap M (Fin 8)) k (.inl x)

/-- Pure constructive splitter for `expanded k Y`: recovers either an old `Y` vertex
or an internal `expanded k X` vertex whose `iterMap M k` image is `y`. -/
private def splitExpanded {X Y : Type} :
    (k : Nat) → expanded k Y → Y ⊕ { z : expanded k X // ∀ x : X, z ≠ oldVertex k x }
  | 0, y => .inl y
  | k + 1, y =>
    match splitExpanded (X := X ⊕ Fin 8) (Y := Y ⊕ Fin 8) k y with
    | .inl (.inl u) => .inl u
    | .inl (.inr i) =>
      .inr ⟨oldVertex k (.inr i), fun x eqv => by
        have e : (Sum.inr i : X ⊕ Fin 8) = .inl x := oldVertex_inj' k eqv
        cases e⟩
    | .inr ⟨z, hz⟩ =>
      .inr ⟨z, fun x eqv => hz (.inl x) eqv⟩

private theorem splitExpanded_spec {X Y : Type} (M : PortMap X Y) (k : Nat) (y : expanded k Y) :
    match splitExpanded (X := X) k y with
    | .inl u => y = oldVertex k u
    | .inr ⟨z, _⟩ => y = (iterMap M k).point z := by
  match k with
  | 0 => rfl
  | k + 1 =>
    have ih := splitExpanded_spec (extendMap M (Fin 8)) k y
    dsimp only [splitExpanded]
    cases hs : splitExpanded (X := X ⊕ Fin 8) (Y := Y ⊕ Fin 8) k y with
    | inl v =>
      rw [hs] at ih
      cases v with
      | inl u => exact ih
      | inr i => exact ih.trans (iterMap_old_point' (extendMap M (Fin 8)) k (.inr i)).symm
    | inr p =>
      rcases p with ⟨z, hz⟩
      rw [hs] at ih
      exact ih

/-- Pure constructive splitter for a single `install g (op.map loc)` step. -/
def splitInstall [DecidableEq W] (g : SlotGraph W) (loc : V → W) (op : Patch V)
    (y : (install g (op.map loc)).Vertex) : W ⊕ Fin (rowCount op) :=
  match op with
  | .single a =>
    match y with
    | .inl u => .inl u
    | .inr i => .inr (templateToRow (.single a) (.inr i) (fun _ eqv => by cases eqv))
  | .crossing a b =>
    match splitExpanded (X := Core (Fin 8)) 5 y with
    | .inl (.inl (.inl u)) => .inl u
    | .inl (.inl (.inr i)) =>
      .inr (templateToRow (.crossing a b) (oldVertex 5 (.inl (.inr i))) (fun k eqv => by
        have e : (Sum.inl (.inr i) : Core (Fin 8)) = .inl (.inl k) := oldVertex_inj' 5 eqv
        cases e))
    | .inl (.inr r) =>
      .inr (templateToRow (.crossing a b) (oldVertex 5 (.inr r)) (fun k eqv => by
        have e : (Sum.inr r : Core (Fin 8)) = .inl (.inl k) := oldVertex_inj' 5 eqv
        cases e))
    | .inr ⟨z, hz⟩ =>
      .inr (templateToRow (.crossing a b) z (fun k eqv => hz (.inl (.inl k)) eqv))

private theorem splitInstall_spec [DecidableEq W] (g : SlotGraph W) (loc : V → W) (op : Patch V)
    (sep : Separated (op.map loc)) (y : (install g (op.map loc)).Vertex) :
    match splitInstall g loc op y with
    | .inl u => y = (install g (op.map loc)).original u
    | .inr r => y = (mappedBasedMap g loc op sep).point (templateVertex op r) := by
  cases op with
  | single a =>
    cases y with
    | inl u => rfl
    | inr i =>
      dsimp only [splitInstall]
      rw [templateVertex_templateToRow (.single a)]
      rfl
  | crossing a b =>
    let t := terminals (k := 3) g (fourSlots ((loc a.1.1, a.1.2), (loc a.2.1, a.2.2))
      ((loc b.1.1, b.1.2), (loc b.2.1, b.2.2))) sep
    let m' := extendMap (extendMap t (Fin 8)) (Fin 4 × Bool)
    have hsp := splitExpanded_spec m' 5 y
    dsimp only [splitInstall]
    cases hs : splitExpanded (X := Core (Fin 8)) 5 y with
    | inl v =>
      rw [hs] at hsp
      rcases v with (u | i) | r
      · exact hsp
      · dsimp only
        rw [templateVertex_templateToRow (.crossing a b)]
        exact hsp.trans (iterMap_old_point' m' 5 (.inl (.inr i))).symm
      · dsimp only
        rw [templateVertex_templateToRow (.crossing a b)]
        exact hsp.trans (iterMap_old_point' m' 5 (.inr r)).symm
    | inr p =>
      rcases p with ⟨z, hz⟩
      rw [hs] at hsp
      dsimp only
      rw [templateVertex_templateToRow (.crossing a b)]
      exact hsp

private theorem sepRest [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (op : Patch V) (rest : List (Patch V)) (sep : ∀ op' ∈ op :: rest, Separated (op'.map loc)) :
    ∀ op' ∈ rest, Separated (op'.map ((install g (op.map loc)).original ∘ loc)) :=
  fun op' h' =>
    separated_map_comp loc (install g (op.map loc)).original
      (fun e => (install g (op.map loc)).injective e) op' (sep op' (List.mem_cons_of_mem _ h'))

/-- Pure, constructive inverse map from `(patchProgram g loc ops).Vertex` to `ProgramVertex W ops`. -/
def graphToProgramVertex [DecidableEq W] (g : SlotGraph W) (loc : V → W) :
    (ops : List (Patch V)) → (patchProgram g loc ops).Vertex → ProgramVertex W ops
  | [], y => .base y
  | op :: rest, y =>
    let a := install g (op.map loc)
    letI := a.decEq
    match graphToProgramVertex a.graph (a.original ∘ loc) rest y with
    | .hub j r => .hub j.succ r
    | .base w =>
      match splitInstall g loc op w with
      | .inl u => .base u
      | .inr r => .hub ⟨0, Nat.succ_pos _⟩ r

theorem programVertexToGraph_graphToProgramVertex [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    (y : (patchProgram g loc ops).Vertex) :
    programVertexToGraph g loc ops sep (graphToProgramVertex g loc ops y) = y := by
  match ops with
  | [] => rfl
  | op :: rest =>
    let a := install g (op.map loc)
    letI := a.decEq
    let b := patchProgram a.graph (a.original ∘ loc) rest
    have sep₀ : Separated (op.map loc) := sep op (List.mem_cons_self ..)
    have sepR := sepRest g loc op rest sep
    have ih := programVertexToGraph_graphToProgramVertex a.graph (a.original ∘ loc) rest sepR y
    dsimp only [graphToProgramVertex]
    cases hg : graphToProgramVertex a.graph (a.original ∘ loc) rest y with
    | hub j r =>
      rw [hg] at ih
      exact ih
    | base w =>
      rw [hg] at ih
      dsimp only
      have hsp := splitInstall_spec g loc op sep₀ w
      cases hsi : splitInstall g loc op w with
      | inl u =>
        rw [hsi] at hsp
        dsimp only
        change b.original (a.original u) = y
        rw [← hsp]
        exact ih
      | inr r =>
        rw [hsi] at hsp
        dsimp only
        change b.original ((mappedBasedMap g loc op sep₀).point (templateVertex op r)) = y
        rw [← hsp]
        exact ih

theorem graphToProgramVertex_programVertexToGraph [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    (v : ProgramVertex W ops) :
    graphToProgramVertex g loc ops (programVertexToGraph g loc ops sep v) = v :=
  programVertexToGraph_injective g loc ops sep
    (programVertexToGraph_graphToProgramVertex g loc ops sep (programVertexToGraph g loc ops sep v))

/-- Bundled constructive bijection between `ProgramVertex W ops` and `(patchProgram g loc ops).Vertex`. -/
structure ProgramVertexBijection [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) where
  toGraph : ProgramVertex W ops → (patchProgram g loc ops).Vertex
  fromGraph : (patchProgram g loc ops).Vertex → ProgramVertex W ops
  left_inv : ∀ v, fromGraph (toGraph v) = v
  right_inv : ∀ y, toGraph (fromGraph y) = y

def programVertexBijection [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc)) :
    ProgramVertexBijection g loc ops where
  toGraph := programVertexToGraph g loc ops sep
  fromGraph := graphToProgramVertex g loc ops
  left_inv := graphToProgramVertex_programVertexToGraph g loc ops sep
  right_inv := programVertexToGraph_graphToProgramVertex g loc ops sep

end DiceReduction.Plesnik.PortGraphs
