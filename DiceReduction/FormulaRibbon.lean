import DiceReduction.FormulaBoard
import DiceReduction.GraphRibbonBits

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation GraphBit PortGraphs Encoding

attribute [local irreducible] routedProgram hubPiece hubPlacement formulaSpokes

/-- Quadratic ordinal pairing for a station or hub index and an internal edge. -/
def edgePair (x y : Nat) := (x+y)*(x+y)+x

private theorem pair_lt {a b c d : Nat} (h : a+b<c+d) : edgePair a b < edgePair c d := by
  have le := Nat.mul_le_mul (show a+b+1 ≤ c+d by omega) (show a+b+1 ≤ c+d by omega)
  simp only [Nat.succ_mul,Nat.mul_succ] at le
  unfold edgePair
  omega

theorem edgePair_inj {a b c d : Nat} (eq : edgePair a b=edgePair c d) : a=c ∧ b=d := by
  have s : a+b=c+d := by
    by_cases h : a+b<c+d
    · exact False.elim ((Nat.ne_of_lt (pair_lt h)) eq)
    by_cases h' : c+d<a+b
    · exact False.elim ((Nat.ne_of_lt (pair_lt h')) eq.symm)
    omega
  unfold edgePair at eq
  rw [s] at eq
  omega

def localPoint {m} (p : Fin m × Bool) := 2*p.1.val+p.2.toNat

private theorem localPoint_inj {a b : Fin m × Bool} (h : localPoint a=localPoint b) : a=b := by
  rcases a with ⟨a,a'⟩
  rcases b with ⟨b,b'⟩
  cases a' <;> cases b' <;> simp [localPoint] at h <;> first
    | exact Prod.ext (Fin.ext (by omega : a.val=b.val)) rfl
    | omega

def railPoint {F : Formula n} (i : RailIndex F) (z : (railInternal F i).J) : Nat :=
  match h : railAt F i with
  | .clause _ => localPoint ((clausePlacement F i h).unseg z)
  | .relay _ _ | .variable _ _ | .spare _ =>
    localPoint ((polygonPlacement F i (fun c e => by rw [h] at e; contradiction)).unseg z)

private theorem railPoint_inj {F : Formula n} (i : RailIndex F) (x y : (railInternal F i).J)
    (h : railPoint i x = railPoint i y) : x=y := by
  unfold railPoint at h
  split at h <;> rename_i eqn
  all_goals
    have e := localPoint_inj h
    first
    | simpa only [StationPlacement.right] using congrArg (clausePlacement F i eqn).seg e
    | simpa only [StationPlacement.right] using congrArg
        (polygonPlacement F i (fun c hc => by rw [eqn] at hc; contradiction)).seg e

def spineDartKey (i : Nat) (b : Bool) := 3*(2*i+b.toNat)
def stationDartKey (i p : Nat) := 3*edgePair i p+1
def hubDartKey (k p : Nat) := 3*edgePair k p+2

/-- A compact integer name for each dart, independent of any list search.
Hub indices are positions in the serialized installation program. -/
def surfaceDartKey {F : Formula n} (s : SpokeData F) : SurfaceDart s → Nat
  | .inl (.inl (i,b)) => spineDartKey i.val b
  | .inl (.inr ⟨i,p⟩) => stationDartKey i.val (railPoint i p)
  | .inr ⟨h,p⟩ => hubDartKey (hubToOp F h).val (localPoint ((hubPlacement s h).unseg p))

theorem surfaceDartKey_inj {F : Formula n} (s : SpokeData F) (x y : SurfaceDart s)
    (eq : surfaceDartKey s x=surfaceDartKey s y) : x=y := by
  rcases x with (⟨i,b⟩|⟨i,x⟩)|⟨i,x⟩ <;> rcases y with (⟨j,d⟩|⟨j,y⟩)|⟨j,y⟩
  all_goals simp only [surfaceDartKey,spineDartKey,stationDartKey,hubDartKey] at eq
  all_goals first | omega | skip
  · have e : (i,b)=(j,d) := localPoint_inj (by change 2*i.val+b.toNat=2*j.val+d.toNat; omega)
    exact congrArg (Sum.inl ∘ Sum.inl) e
  · have ⟨ij,p⟩ := edgePair_inj (show edgePair i.val (railPoint i x)=edgePair j.val (railPoint j y) by omega)
    have same := Fin.ext ij
    subst j
    rw [railPoint_inj i x y p]
  · have ⟨ij,p⟩ := edgePair_inj (show edgePair (hubToOp F i).val _=edgePair (hubToOp F j).val _ from
        Nat.eq_of_mul_eq_mul_left (by decide : 0<3) (Nat.add_right_cancel eq))
    have oi : hubToOp F i=hubToOp F j := Fin.ext ij
    have hi : i=j := by simpa only [opToHub_hubToOp] using congrArg (opToHub F) oi
    subst j
    have ee := localPoint_inj p
    have xy : x=y := by simpa only [(hubPlacement s i).right] using congrArg (hubPlacement s i).seg ee
    rw [xy]

private theorem resolve_arrows [DecidableEq D] {R : Rotation.Map D K} {I : Incidence n}
    (w : ArcWitnesses R I) (root : Fin n) (sphere : Sphere R) (cubic : CubicRows R.rings)
    (trips : ∀ v,(sourceRing I v).length=3) (key : D→Nat) (inj : ∀ a b,key a=key b→a=b) :
    let u := w.cubicRows root sphere cubic trips
    Symbolic.resolve (Symbolic.pack (Ribbon.dictionary w.row key)
      (Ribbon.pieces w.row w.outgoing (key ∘ R.mate))) =
      encodeTables (tablesOf (flipFans I u.flips)) := by
  cases n with
  | zero => exact Fin.elim0 root
  | succ k =>
    let u := w.cubicRows root sphere cubic trips
    let J := flipFans I u.flips
    let T := tablesOf J
    have tr : T.incidence=J := tablesOf_incidence _
    have size (v) : (w.row v).length=3 :=
      cubic _ (w.rows.mem_iff.mpr (List.mem_map.mpr ⟨v,fin_present v,rfl⟩))
    have nonempty : w.row root ≠ [] := by intro e; have h := size root; rw [e] at h; contradiction
    let fallback := (w.row root).head nonempty
    let e := w.edge fallback
    have hi {u v} (h : u∈(T.incidence.incoming v).list) : I.relation u v := by
      rw [tr] at h
      exact (I.arcs u v).mpr ((Degree.orient_mem _ _ _).mp h)
    have ho {u v} (h : v∈(T.incidence.outgoing u).list) : I.relation u v := by
      rw [tr] at h
      exact (Degree.orient_mem _ _ _).mp h
    apply Ribbon.resolve_tables T w.row w.outgoing key R.mate (w.readDart fallback)
      (w.rows.flatten.nodup sphere.distinct) inj size
    · intro v
      rw [tr]
      exact (u.reads cubic).cyclic v
    · intro v a h; exact (w.edge_spec fallback (hi h)).2.2.2
    · intro v a h; exact (w.edge_spec fallback (ho h)).2.2.1
    · intro v a h
      change R.mate (R.mate (e a v)) ∈ w.row a
      rw [sphere.inverse]; exact (w.edge_spec fallback (hi h)).1
    · intro v a h; exact (w.edge_spec fallback (ho h)).2.1

/-- The serializable intermediate contains named row assignments and three
local directed ends per vertex. Its polynomial-time resolver produces the
same two ordered tables as the geometric construction. -/
def formulaRibbon (F : Formula n) : Bits :=
  let s := formulaSpokes F
  let w := surfaceArcWitnesses F s
  let key := surfaceDartKey s
  Symbolic.pack (Ribbon.dictionary w.row key) (Ribbon.pieces w.row w.outgoing (key ∘ (surface s).mate))

theorem formulaRibbon_resolves (F : Formula n) :
    Symbolic.resolve (formulaRibbon F)=encodeTables (formulaTables F) := by
  let s := formulaSpokes F
  let w := surfaceArcWitnesses F s
  have h := resolve_arrows w (numberedGraph F).root (surface_sphere s) (surface_cubic s)
    (numbered_triples F) (surfaceDartKey s) (surfaceDartKey_inj s)
  dsimp only at h
  rw [flipped_base] at h
  exact h

end DiceReduction.Plesnik.Layout
