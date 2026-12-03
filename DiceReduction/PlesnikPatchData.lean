import DiceReduction.GraphSubstitution
import DiceReduction.PlesnikPortGraphs

namespace DiceReduction.Plesnik.PortGraphs
open Graph Graph.Rotation

/-- Numeric encoding of a finite oriented disk. Port numbers follow its
boundary. Internal arc j has outgoing dart k+2*j and incoming dart k+2*j+1. -/
structure DiskData (k e f : Nat) where
  rings : List (List (Fin (k+2*e)))
  fronts : Vector (Fin (k+f)) (2*e)
  nonemptyBoundary : 0<k

namespace DiskData

def decodeDart (v : Fin (k+2*e)) : Fin k ⊕ (Fin e × Bool) :=
  if h : v.val<k then .inl ⟨_,h⟩ else .inr (⟨(v.val-k)/2,by omega⟩,(v.val-k)%2==1)
def decodeFace (v : Fin (k+f)) : Fin k ⊕ Fin f :=
  if h : v.val<k then .inl ⟨_,h⟩ else .inr ⟨v.val-k,by omega⟩

def internalDarts (e : Nat) := (List.finRange e).flatMap fun i => [(i,false),(i,true)]

def side (t : DiskData k e f) (j : Fin e × Bool) : Fin k ⊕ Fin f :=
  decodeFace (t.fronts[2*j.1.val+j.2.toNat]'(by cases j with | mk i b => cases b <;> simp <;> omega))

def patch (t : DiskData k e f) : Patch (Fin k) (Fin e × Bool) (Fin f) where
  rows := t.rings.map (List.map decodeDart)
  internal := internalDarts e
  mate j := (j.1,!j.2)
  front := Sum.elim Sum.inl t.side
  back := Sum.elim (fun i => .inl ⟨(i.val+1)%k,Nat.mod_lt _ t.nonemptyBoundary⟩) (fun j => t.side (j.1,!j.2))
  faces := List.finRange f

def walkB [DecidableEq B] (front back : A→B) (s t : B) : List A → Bool
  | [] => decide (s=t)
  | d::ds => decide (front d=s) && walkB front back (back d) t ds

def cycleB [DecidableEq B] (front back : A→B) : List A → Bool
  | [] => false
  | x::xs => walkB front back (back x) (front x) xs

private theorem walk_sound [DecidableEq B] (front back : A→B) (s t) (xs)
    (ok : walkB front back s t xs=true) : SideWalk front back s xs t := by
  induction xs generalizing s with
  | nil => exact side_walk_nil.mpr (of_decide_eq_true ok)
  | cons a xs ih =>
    simp only [walkB,Bool.and_eq_true] at ok
    obtain ⟨eq,rest⟩ := ok
    exact side_walk_cons.mpr ⟨of_decide_eq_true eq,ih _ rest⟩

theorem cycle_sound [DecidableEq B] (front back : A→B) (xs)
    (ok : cycleB front back xs=true) : SideCycle front back xs := by
  cases xs with
  | nil => contradiction
  | cons a xs => exact side_cycle_cons.mpr (walk_sound front back _ _ _ ok)

def check (t : DiskData k e f) : Bool :=
  let P := t.patch
  decide (P.rows.flatten.Perm ((List.finRange k).map Sum.inl ++ P.internal.map Sum.inr)) &&
  decide P.internal.Nodup &&
  cycleB (fun i : Fin k => (Sum.inl i : Fin k ⊕ Fin f)) (fun i => P.back (.inl i)) (List.finRange k) &&
  P.rows.all (cycleB P.front P.back) &&
  P.faces.all (fun x => P.internal.any (fun j => decide (P.front (.inr j)=.inr x))) &&
  decide P.faces.Nodup &&
  decide (2*P.faces.length+2*P.rows.length=P.internal.length+2)

theorem fills {t : DiskData k e f} (ok : t.check=true) : Fills t.patch (List.finRange k) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨layout,nd⟩,boundary⟩,cycles⟩,reached⟩,faces⟩,euler⟩ := ok
  refine ⟨layout,nd,?_,?_,?_,fun _ _ => rfl,cycle_sound _ _ _ boundary,
    fun _ => rfl,fun row h => cycle_sound _ _ _ (cycles row h),faces,?_,?_,euler⟩
  · rintro ⟨i,b⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,by cases b <;> simp⟩
  · rintro ⟨i,b⟩; cases b <;> rfl
  · rintro ⟨i,b⟩; cases b <;> intro eq <;> cases eq
  · intro _ x _; exact List.mem_ofFn.mpr ⟨x,rfl⟩
  · intro x hx
    obtain ⟨j,_,yes⟩ := List.any_eq_true.mp (reached x hx)
    exact ⟨j,of_decide_eq_true yes⟩

/-- Recover the directed graph from the rotations. Each even terminal
supplies an incoming arc and each odd terminal receives an outgoing arc. -/
def atRow (t : DiskData k e f) (dart : Nat) : Nat :=
  k + t.rings.findIdx (fun row => row.any (fun d => d.val==dart))

def directedWith (t : DiskData k e f) (incoming : Nat→Bool) : List (Nat × Nat) :=
  ((List.range k).map (fun i => if incoming i then (i,t.atRow i) else (t.atRow i,i))) ++
    ((List.range e).map (fun j => (t.atRow (k+2*j),t.atRow (k+2*j+1))))

def directed (t : DiskData k e f) := t.directedWith (fun i => i%2==0)

def edges (xs : List (List Nat)) : List (Nat × Nat) :=
  xs.zipIdx.flatMap fun (row,i) => row.map (i,·)

end DiskData
end DiceReduction.Plesnik.PortGraphs

