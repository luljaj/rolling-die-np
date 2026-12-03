import DiceReduction.PlesnikFormula

namespace DiceReduction.Plesnik.Layout

/-- One slab between two consecutive relay columns: only the two lanes
    at k and k+1 cross. All other lanes stay at the same vertical position. -/
def swapAt : Nat → List A → List A
  | 0, a::b::tail => b::a::tail
  | k+1, a::tail => a::swapAt k tail
  | _, xs => xs

def route (word : List Nat) (xs : List A) := word.foldl (fun row k => swapAt k row) xs

theorem swap_perm (k : Nat) (xs : List A) : (swapAt k xs).Perm xs := by
  induction k generalizing xs with
  | zero => match xs with
    | [] | [_] => exact List.Perm.refl _
    | a::b::xs => exact List.Perm.swap a b xs
  | succ k ih => cases xs with
    | nil => exact List.Perm.nil
    | cons a xs => exact (ih xs).cons a

theorem route_perm (word : List Nat) (xs : List A) : (route word xs).Perm xs := by
  induction word generalizing xs with
  | nil => exact List.Perm.refl _
  | cons k word ih => exact (ih _).trans (swap_perm k xs)

theorem route_append (a b : List Nat) (xs : List A) : route (a++b) xs=route b (route a xs) := by
  simp [route]

theorem route_keep (word : List Nat) (x : A) (xs : List A) :
    route (word.map (·+1)) (x::xs) = x::route word xs := by
  induction word generalizing xs with
  | nil => rfl
  | cons k word ih => exact ih _

/-- Bubble the item at the end of the prefix to its beginning. -/
def bubble : Nat → List Nat
  | 0 => []
  | k+1 => (bubble k).map (·+1) ++ [0]

theorem bubble_route (before : List A) (a : A) (after : List A) :
    route (bubble before.length) (before++a::after)=a::(before++after) := by
  induction before with
  | nil => rfl
  | cons b before ih => simp [bubble,route_append,route_keep,ih]; rfl

theorem bubble_len (k : Nat) : (bubble k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bubble,ih]

theorem bubble_in {i k : Nat} (h : i∈bubble k) : i<k := by
  induction k generalizing i with
  | zero => contradiction
  | succ k ih =>
    rcases List.mem_append.mp h with rest|z
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp rest
      have := ih hj; omega
    · simp at z; omega

def reorder [DecidableEq A] : List A → List A → List Nat
  | _, [] => []
  | xs, t::ts => bubble (xs.idxOf t) ++ (reorder (xs.erase t) ts).map (·+1)

theorem locate [DecidableEq A] (xs : List A) (a : A) (mem : a∈xs) :
    ∃ pre post, xs=pre++a::post ∧ xs.erase a=pre++post ∧ xs.idxOf a=pre.length := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : x=a
    · subst x; exact ⟨[],xs,rfl,by simp,by simp⟩
    · obtain ⟨pre,post,h,erase,idx⟩ := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
      exact ⟨x::pre,post,congrArg (x::·) h,by simp [List.erase_cons,beq_eq_false_iff_ne.mpr eq,erase],
        by simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr eq,idx]⟩

/-- A schedule of at most k² crossing slabs for any permutation of k named
    occurrences, with every claimed adjacent transposition in range. -/
theorem reorder_correct [DecidableEq A] (xs ys : List A) (perm : xs.Perm ys) :
    route (reorder xs ys) xs=ys ∧
    (∀ i∈reorder xs ys, i+1<xs.length) ∧ (reorder xs ys).length≤xs.length*xs.length := by
  induction ys generalizing xs with
  | nil => exact ⟨by simpa [reorder,route] using perm,by simp [reorder],by simp [reorder]⟩
  | cons t ts ih =>
    have mem := perm.mem_iff.mpr (List.mem_cons_self (a:=t) (l:=ts))
    obtain ⟨pre,post,split,er,num⟩ := locate xs t mem
    have tail : (xs.erase t).Perm ts := List.Perm.cons_inv ((List.perm_cons_erase mem).symm.trans perm)
    obtain ⟨r,fit,count⟩ := ih _ tail
    have len : xs.length=(xs.erase t).length+1 := by rw [List.length_erase_of_mem mem]; have := perm.length_eq; simp_all
    have first : route (bubble (xs.idxOf t)) xs=t::xs.erase t := by
      rw [num,er,split]
      exact bubble_route .. 
    have k := List.idxOf_lt_length mem
    refine ⟨by simp [reorder,route_append,first,route_keep,r],?_,?_⟩
    · intro i hi
      rcases List.mem_append.mp hi with h|h
      · have v := bubble_in h; omega
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        have := fit j hj; omega
    · simp only [reorder,List.length_append,List.length_map,bubble_len]
      rw [len,Nat.succ_mul,Nat.mul_succ]; omega

abbrev Occurrence (F : Formula n) := Fin F.length × Fin 3
def occurrences (F : Formula n) : List (Occurrence F) :=
  (List.finRange F.length).flatMap fun j => (List.finRange 3).map fun k => (j,k)

def target (F : Formula n) (o : Occurrence F) : Fin n × Bool := F[o.1.val] o.2

def buckets (n : Nat) : List (Fin n × Bool) := (List.finRange n).flatMap fun i => [(i,true),(i,false)]

def grouped (F : Formula n) := (buckets n).flatMap fun key => (occurrences F).filter (fun o => decide (target F o=key))

theorem bucket_nodup (n : Nat) : (buckets n).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => by simp,?_⟩
  have nd : (List.finRange n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    simp [List.finRange]; omega
  apply nd.imp
  intro i j diff u hu v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [diff]

theorem bucket_all (key : Fin n × Bool) : key∈buckets n := by
  obtain ⟨i,b⟩ := key
  exact List.mem_flatMap.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,by cases b <;> simp⟩

private theorem partition_perm [DecidableEq B] (keys : List B) (nd : keys.Nodup)
    (xs : List A) (f : A → B) (valid : ∀ x∈xs, f x∈keys) :
    (keys.flatMap (fun k => xs.filter (fun x => decide (f x=k)))).Perm xs := by
  induction keys generalizing xs with
  | nil => cases xs with
    | nil => exact List.Perm.nil
    | cons x xs => have := valid x (by simp); contradiction
  | cons k ks ih =>
    let p := fun x => decide (f x=k)
    let rest := xs.filter (fun x => !(p x))
    have keep (j : B) (hj : j∈ks) : rest.filter (fun x => decide (f x=j))=xs.filter (fun x => decide (f x=j)) := by
      have neq : j≠k := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hj)
      rw [show rest=xs.filter (fun x => !(p x)) from rfl,List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases e : f x=j <;> simp [p,e,neq]
    have args : ks.flatMap (fun j => rest.filter (fun x => decide (f x=j))) =
        ks.flatMap (fun j => xs.filter (fun x => decide (f x=j))) :=
      congrArg List.flatten (List.map_congr_left keep)
    have remaining (x : A) (hx : x∈rest) : f x∈ks := by
      obtain ⟨inside,skip⟩ := List.mem_filter.mp hx
      exact (List.mem_cons.mp (valid x inside)).resolve_left (by simpa [p] using skip)
    have rec := ih (List.nodup_cons.mp nd).2 rest remaining
    rw [args] at rec
    exact (rec.append_left (xs.filter p)).trans (List.filter_append_perm p xs)

theorem grouped_perm (F : Formula n) : (grouped F).Perm (occurrences F) :=
  partition_perm (buckets n) (bucket_nodup _) (occurrences F) (target F) (fun _ _ => bucket_all _)

def schedule (F : Formula n) := reorder (occurrences F) (grouped F)

theorem occurrence_schedule (F : Formula n) :
    route (schedule F) (occurrences F)=grouped F ∧
    (∀ i∈schedule F, i+1<3*F.length) ∧ (schedule F).length≤(3*F.length)*(3*F.length) := by
  have length : (occurrences F).length=3*F.length := by
    simp [occurrences,List.length_flatMap,List.map_const',Nat.mul_comm]
  simpa only [schedule,length] using reorder_correct _ _ (grouped_perm F).symm

end DiceReduction.Plesnik.Layout
