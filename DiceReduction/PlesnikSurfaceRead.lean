import DiceReduction.PlesnikBoardBridge
import DiceReduction.PlesnikSurfaceDegrees

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation

private theorem perm_two {row : List D} {a b : D} (h : row.Perm [a,b]) :
    row=[a,b] ∨ row=[b,a] := by
  cases row with
  | nil => have := h.length_eq; contradiction
  | cons x xs =>
    have mem := h.mem_iff.mp List.mem_cons_self
    rcases List.mem_cons.mp mem with rfl|m
    · exact Or.inl (congrArg (List.cons _) h.cons_inv.eq_singleton)
    · have eqv : x=b := List.mem_singleton.mp m
      subst x
      exact Or.inr (congrArg (List.cons _) (h.trans (List.Perm.swap _ _ [])).cons_inv.eq_singleton)

private theorem perm_three {row : List D} {a b c : D} (h : row.Perm [a,b,c]) :
    row=[a,b,c] ∨ row=[a,c,b] ∨ row=[b,a,c] ∨ row=[b,c,a] ∨ row=[c,a,b] ∨ row=[c,b,a] := by
  cases row with
  | nil => have := h.length_eq; contradiction
  | cons x xs =>
    have mem := h.mem_iff.mp List.mem_cons_self
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · rcases perm_two h.cons_inv with rfl|rfl <;> simp
    · rcases perm_two (h.trans (List.Perm.swap _ _ [_])).cons_inv with rfl|rfl <;> simp
    · have move : [a,b,x].Perm [x,a,b] := List.perm_middle (l₁:=[a,b]) (l₂:=[])
      rcases perm_two (h.trans move).cons_inv with rfl|rfl <;> simp

private def fanRow (p q : Ports V) (incoming outgoing : V→D) (flip : Bool) :=
  ((Degree.orient p flip).list.map incoming) ++ ((Degree.orient q flip).list.map outgoing)

/-- Test all possible cyclic starting positions. This is used on rows of length three. -/
def ringFits [DecidableEq D] (xs ys : List D) :=
  (List.range (xs.length+1)).any fun i => decide (ys=xs.drop i ++ xs.take i)

theorem ringFits_spec [DecidableEq D] (xs ys : List D) :
    ringFits xs ys=true ↔ ∃ pre post,xs=pre++post ∧ ys=post++pre := by
  constructor
  · intro h
    obtain ⟨i,_,eqv⟩ := List.any_eq_true.mp h
    exact ⟨xs.take i,xs.drop i,(List.take_append_drop ..).symm,of_decide_eq_true eqv⟩
  · rintro ⟨pre,post,rfl,rfl⟩
    exact List.any_eq_true.mpr ⟨pre.length,List.mem_range.mpr (by simp;omega),by simp⟩

private theorem turn_three [DecidableEq D] (p q : Ports V) (fi fo : V→D) (xs : List D)
    (width : xs.length=3) (perm : xs.Perm (fanRow p q fi fo false)) :
    ∃ flag,ringFits xs (fanRow p q fi fo flag)=true := by
  obtain ⟨a,ai,ha⟩ := p
  obtain ⟨b,bi,hb⟩ := q
  have total := perm.length_eq.symm.trans width
  cases ai <;> cases bi <;> simp [fanRow,Degree.orient,Ports.list] at total perm ⊢
  all_goals
    rcases perm_three perm with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact Or.inl ((ringFits_spec ..).mpr ⟨[],_,rfl,rfl⟩)
      | exact Or.inl ((ringFits_spec ..).mpr ⟨[_],_,rfl,rfl⟩)
      | exact Or.inl ((ringFits_spec ..).mpr ⟨[_,_],_,rfl,rfl⟩)
      | exact Or.inr ((ringFits_spec ..).mpr ⟨[],_,rfl,rfl⟩)
      | exact Or.inr ((ringFits_spec ..).mpr ⟨[_],_,rfl,rfl⟩)
      | exact Or.inr ((ringFits_spec ..).mpr ⟨[_,_],_,rfl,rfl⟩)

def flipFans (I : Incidence n) (flag : Fin n→Bool) : Incidence n where
  incoming v := Degree.orient (I.incoming v) (flag v)
  outgoing v := Degree.orient (I.outgoing v) (flag v)
  arcs u v := by rw [Degree.orient_mem,Degree.orient_mem,I.arcs]

/-- A geometric identification only has to supply incident darts as unordered
triples. Their cyclic order is recovered by a finite cut test at each vertex. -/
structure UnorderedRows {D K} (R : Rotation.Map D K) (I : Incidence n) where
  dart : SourceDart (Fin n) → D
  row : Fin n → List D
  rows : R.rings.Perm ((List.finRange n).map row)
  incidence : ∀ v, (row v).Perm ((sourceRing I v).map dart)
  mates : ∀ e∈sourceEdges I,R.mate (dart (.outgoing e.1 e.2))=dart (.incoming e.1 e.2)

def UnorderedRows.flips [DecidableEq D] {R : Rotation.Map D K} {I : Incidence n}
    (w : UnorderedRows R I) (v : Fin n) :=
  !ringFits (w.row v) ((sourceRing I v).map w.dart)

def UnorderedRows.reads [DecidableEq D] {R : Rotation.Map D K} {I : Incidence (k+1)}
    (w : UnorderedRows R I) (cubic : CubicRows R.rings) : Reads R (flipFans I w.flips) where
  dart := w.dart
  row := w.row
  rows := w.rows
  cyclic v := by
    let fi := fun u=>w.dart (.incoming u v)
    let fo := fun u=>w.dart (.outgoing v u)
    have base : (sourceRing I v).map w.dart = fanRow (I.incoming v) (I.outgoing v) fi fo false := by
      simp [sourceRing,fanRow,Degree.orient,fi,fo,List.map_append,List.map_map,Function.comp_def]
    have target : (sourceRing (flipFans I w.flips) v).map w.dart =
        fanRow (I.incoming v) (I.outgoing v) fi fo (w.flips v) := by
      simp [sourceRing,fanRow,flipFans,fi,fo,List.map_append,List.map_map,Function.comp_def]
    have size := cubic _ (w.rows.mem_iff.mpr (List.mem_map.mpr ⟨v,fin_present v,rfl⟩))
    obtain ⟨flag,fit⟩ := turn_three _ _ fi fo _ size (base ▸ w.incidence v)
    rw [target,←ringFits_spec]
    unfold flips
    rw [base]
    cases start : ringFits (w.row v) (fanRow (I.incoming v) (I.outgoing v) fi fo false) with
    | true => exact start
    | false =>
      cases flag with
      | false => rw [start] at fit; contradiction
      | true => exact fit
  mates := by
    rintro ⟨u,v⟩ present
    exact w.mates _ ((source_edge_mem I u v).mpr ((Degree.orient_mem _ _ v).mp
      ((source_edge_mem _ u v).mp present)))

theorem UnorderedRows.plane [DecidableEq D] {R : Rotation.Map D K} {I : Incidence n}
    (w : UnorderedRows R I) (nonempty : Fin n) (cubic : CubicRows R.rings) (sphere : Sphere R) :
    HasPlaneRows (flipFans I w.flips) := by
  classical
  cases n with
  | zero => exact Fin.elim0 nonempty
  | succ k => exact hasPlaneRows_of_dcel ((w.reads cubic).dcel sphere)

private theorem orient_plain (p : Ports V) : Degree.orient p false=p := by
  obtain ⟨a,e,d⟩ := p
  cases e <;> rfl

private theorem flip_incidence (F : Formula n) (flags : Fin (numbering F).size→Bool) :
    flipFans (Degree.incidence F (fun _=>false) (fun _=>false)) flags =
      Degree.incidence F flags flags := by
  simp only [flipFans,Degree.incidence,orient_plain]

private theorem board_of_identified {D K} (F : Formula n) (R : Rotation.Map D K)
    (w : UnorderedRows R (Degree.incidence F (fun _=>false) (fun _=>false)))
    (sphere : Sphere R) (cubic : CubicRows R.rings) :
    ∃ b, (Encoding.language (Encoding.input b) ↔ ∃ a,satisfies a F) ∧
      ∀ p : InitialFaces, ∀ h : p.standard, ∀ fixed : Bool,
        Verifier.markedLanguage p fixed (Encoding.input (p.board h b)) ↔ ∃ a,satisfies a F := by
  letI : DecidableEq D := Classical.typeDecidableEq _
  have plane := w.plane (numberedGraph F).root cubic sphere
  rw [flip_incidence] at plane
  exact board_of_numbered_embedding F w.flips w.flips plane

/-- Direct composition of an unordered edge identification on the actual
surface with the binary board reduction. All per-vertex flip flags are derived. -/
theorem board_of_surface_rows (F : Formula n) (s : SpokeData F)
    (w : UnorderedRows (surface s) (Degree.incidence F (fun _=>false) (fun _=>false))) :
    ∃ b, (Encoding.language (Encoding.input b) ↔ ∃ a,satisfies a F) ∧
      ∀ p : InitialFaces, ∀ h : p.standard, ∀ fixed : Bool,
        Verifier.markedLanguage p fixed (Encoding.input (p.board h b)) ↔ ∃ a,satisfies a F :=
  board_of_identified F (surface s) w (surface_sphere s) (surface_cubic s)

end DiceReduction.Plesnik.Layout
