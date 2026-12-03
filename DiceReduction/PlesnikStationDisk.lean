import DiceReduction.GraphPageBlocks

namespace DiceReduction.Plesnik.StationDisk
open Graph Graph.Rotation

/-! A double station, after subdividing any number of sites on its two
parallel arcs, is a polygon. Exactly one boundary port attaches to each
polygon vertex: the spine entrance, the exit, or a spoke. -/

abbrev Port (n : Nat) := Fin (n+1)
abbrev Internal (n : Nat) := Port n × Bool

def ends (x : Port n) : List (Internal n) := [(x,false),(spinePrev x,true)]
def row (x : Port n) : List (Port n ⊕ Internal n) :=
  Sum.inl x :: (ends x).map Sum.inr

def disk (n : Nat) : Patch (Port n) (Internal n) Unit where
  rows := (List.finRange (n+1)).map row
  internal := (List.finRange (n+1)).flatMap ends
  mate j := (j.1,!j.2)
  front
    | .inl i => .inl i
    | .inr (j,false) => .inl (spineNext j)
    | .inr (_,true) => .inr ()
  back
    | .inl i => .inl (spineNext i)
    | .inr (_,false) => .inr ()
    | .inr (j,true) => .inl (spineNext j)
  faces := [()]

private theorem separate (xs : List (Port n)) : (xs.map row).flatten.Perm
    (xs.map Sum.inl ++ (xs.flatMap ends).map Sum.inr) := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    simp only [List.map_cons,List.flatten_cons,row,List.flatMap_cons,List.map_append,List.cons_append]
    apply List.Perm.cons
    apply ((ih.append_left ((ends x).map Sum.inr))).trans
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁:=(ends x).map Sum.inr) (l₂:=xs.map Sum.inl)).append_right ((xs.flatMap ends).map Sum.inr)

private theorem unique (n : Nat) : ((List.finRange (n+1)).flatMap ends).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _=>by simp [ends],(fin_unique _).imp ?_⟩
  intro i j ne x hx y hy eq
  subst y
  simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with h|h <;> simp_all
  exact ne (by simpa using congrArg spineNext h)

private def atIndex (n k : Nat) : Port n := if h:k<n+1 then ⟨k,h⟩ else 0

theorem bankCycle (n : Nat) {K : Type} :
    SideCycle (fun i : Port n => (Sum.inl i : Port n ⊕ K))
      (fun i => .inl (spineNext i)) (List.finRange (n+1)) := by
  let xs := List.finRange (n+1)
  have pref (k : Nat) (hk : k≤n+1) : SideWalk (fun i : Port n => (Sum.inl i : Port n ⊕ K))
      (fun i=>.inl (spineNext i)) (.inl 0) (xs.take k) (.inl (atIndex n k)) := by
    induction k with
    | zero => simp [atIndex]
    | succ k ih =>
      have h : k<xs.length := by simp [xs]; omega
      rw [List.take_succ_eq_append_getElem h]
      apply (ih (by omega)).join
      have curr : xs[k]=(atIndex n k) := by apply Fin.ext; simp [xs,atIndex,show k<n+1 by omega]
      have next : spineNext xs[k]=atIndex n (k+1) := by
        by_cases lt:k<n <;> apply Fin.ext <;> simp [spineNext,atIndex,xs,lt,show k+1<n+1 ↔ k<n by omega]
      rw [←curr,←next]; exact .step _ (.empty _)
  have all := pref (n+1) (by omega)
  rw [List.take_of_length_le (by simp [xs])] at all
  exact ⟨.inl 0,by simpa [xs,atIndex] using all⟩

theorem fills (n : Nat) : Fills (disk n) (List.finRange (n+1)) := by
  refine ⟨separate _,unique _,?_,?_,?_,fun _ _ => rfl,bankCycle _,?_,?_,by simp [disk],?_,?_,?_⟩
  · rintro ⟨j,b⟩
    cases b with
    | false => exact List.mem_flatMap.mpr ⟨j,List.mem_ofFn.mpr ⟨j,rfl⟩,by simp [ends]⟩
    | true => exact List.mem_flatMap.mpr ⟨spineNext j,List.mem_ofFn.mpr ⟨_,rfl⟩,by simp [ends]⟩
  · rintro ⟨j,b⟩; cases b <;> rfl
  · rintro ⟨j,b⟩; cases b <;> intro eq <;> cases eq
  · rintro ⟨j,b⟩; cases b <;> rfl
  · intro r hr; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    simp [row,ends,disk]
  · intro _ _ _; simp [disk]
  · rintro ⟨⟩ _; exact ⟨(0,true),rfl⟩
  · simp [disk,ends,List.length_flatMap,List.map_const',Nat.mul_comm]; omega

end DiceReduction.Plesnik.StationDisk

