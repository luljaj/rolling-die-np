import DiceReduction.RowLocal

namespace DiceReduction.Network
open DiceSwitch Printer Strip StrandCounts

theorem switch_rows_iff (c : Port → Bool) (w y a : Nat) (fit : a+5≤w) (m : Bool) :
    boundaryRow c w y ∈ previous (.switch a) m (boundaryRow c w (y+20)) ↔
    Agrees c (switchWires w y a m) := by
  let u := fun x => c (.seam y x)
  let v := fun x => c (.seam (y+20) x)
  change slice u 0 w ∈ carry a _ (slice v 0 w) ↔ _
  rw [cut_at u fit,cut_at v fit]
  have prefixEq := mem_carried (p:=slice u 0 a) (q:=slice v 0 a)
    (x:=slice u a 5 ++ slice u (a+5) (w-(a+5))) (y:=slice v a 5 ++ slice v (a+5) (w-(a+5)))
    (by simp) (switchRows m)
  simp only [slice_length] at prefixEq
  rw [prefixEq,switch_memory m (by simp) (by simp),switch_pairs m _ _ (by simp) (by simp),
    equal_slices,equal_slices]
  rw [switchWires,agrees_append,agrees_through]
  simp only [Agrees,List.mem_map,forall_exists_index,and_imp,
    forall_apply_eq_imp_iff₂, inactiveCols,List.mem_append,List.mem_range,List.mem_range'_1]
  simp only [u,v,pin_lookup,Nat.zero_add,Nat.zero_le,true_implies]
  constructor
  · rintro ⟨pre,active,post⟩
    refine ⟨?_,?_⟩
    · exact active
    · intro x h
      rcases h with left | ⟨lo,hi⟩
      · exact pre x left
      · exact post x lo (by omega)
  · rintro ⟨center,exterior⟩
    exact ⟨fun x hx => exterior x (Or.inl hx), center,
      fun x lo hi => exterior x (Or.inr ⟨lo,by omega⟩)⟩

theorem rigid_rows_iff (c : Port → Bool) (w y a : Nat) (fit : a+2≤w) (m : Bool) :
    boundaryRow c w y ∈ previous (.rigid a) m (boundaryRow c w (y+16)) ↔
    Agrees c (rigidWires w y a) := by
  let u := fun x => c (.seam y x)
  let v := fun x => c (.seam (y+16) x)
  change slice u 0 w ∈ carry a _ (slice v 0 w) ↔ _
  rw [cut_at u fit,cut_at v fit]
  have eq := mem_carried (p:=slice u 0 a) (q:=slice v 0 a)
    (x:=slice u a 2 ++ slice u (a+2) (w-(a+2))) (y:=slice v a 2 ++ slice v (a+2) (w-(a+2)))
    (by simp) rigidRows
  simp only [slice_length] at eq
  rw [eq,equal_slices,rigidWires,agrees_append,agrees_through]
  have pair (f : Nat → Bool) : slice f a 2 = [f a,f (a+1)] := rfl
  rw [pair,pair]
  have localLaw (p q r s : Bool) (t b : Row) :
      (p::q::t) ∈ rigidRows (r::s::b) ↔ p=q ∧ r=s ∧ t=b := by
    cases p <;> cases q <;> cases r <;> cases s <;> simp [rigidRows,eq_comm]
  simp only [List.cons_append,List.nil_append,localLaw,equal_slices,Agrees,
    List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    List.mem_filter,List.mem_range,Bool.and_eq_true,bne_iff_ne,Nat.zero_add,Nat.zero_le,true_implies,u,v]
  constructor
  · rintro ⟨pre,p,q,post⟩
    refine ⟨⟨p,q⟩,?_⟩
    rintro x ⟨hx,ne,ne'⟩
    by_cases less : x<a
    · exact pre x less
    · exact post x (by omega) (by omega)
  · rintro ⟨⟨p,q⟩,ext⟩
    exact ⟨fun x hx => ext x ⟨by omega,by omega,by omega⟩,p,q,
      fun x lo hi => ext x ⟨by omega,by omega,by omega⟩⟩

theorem gate_rows_iff (c : Port → Bool) (w y : Nat) (g : Gate) (fit : Fits w g) (m : Bool) :
    boundaryRow c w y ∈ previous g m (boundaryRow c w (y+span g)) ↔
    Agrees c (gateWires w y g m) := by
  cases g with
  | rigid a => exact rigid_rows_iff _ _ _ _ fit _
  | switch a => exact switch_rows_iff _ _ _ _ fit _

theorem slice_pairs (f : Nat → Bool) (s k : Nat) :
    slice f s (2*k) ∈ pairedRows k ↔ ∀ i < k, f (s+2*i)=f (s+2*i+1) := by
  induction k generalizing s with
  | zero => simp [slice,pairedRows]
  | succ k ih =>
    rw [show 2*(k+1)=2+2*k by omega,slice_split]
    have pair : slice f s 2 = [f s,f (s+1)] := rfl
    rw [pair,pairedRows]
    have rest := ih (s+2)
    simp only [List.cons_append,List.nil_append,List.mem_append,List.mem_map,List.cons.injEq,
      exists_eq_right_right,exists_and_right] 
    constructor
    · intro h i hi
      have head : f s=f (s+1) := by rcases h with ⟨_,a,b⟩|⟨_,a,b⟩ <;> simp_all
      have tail : slice f (s+2) (2*k) ∈ pairedRows k := by
        rcases h with ⟨_,ok,_,_,rfl⟩|⟨_,ok,_,_,rfl⟩ <;> exact ok
      cases i with
      | zero => simpa using head
      | succ i =>
        simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using (rest.mp tail i (by omega))
    · intro h
      have hd := h 0 (by omega)
      simp at hd
      have tl := rest.mpr (fun i hi => by
        simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (i+1) (by omega))
      cases e : f s <;> simp_all

theorem bottom_rows_iff (c : Port → Bool) (k y : Nat) :
    boundaryRow c (2*k) y ∈ pairedRows k ↔ Agrees c (bottomWires (2*k) y) := by
  unfold boundaryRow
  rw [slice_pairs]
  simp [Agrees,bottomWires]

theorem top_agrees_iff (c : Port → Bool) (k : Nat) (pos : 0<k) :
    Agrees c (topWires (2*k)) ↔
      c (.endpoint false)=c (.seam 12 0) ∧ c (.endpoint true)=c (.seam 12 1) ∧
      ∀ i, 0<i → i<k → c (.seam 12 (2*i))=c (.seam 12 (2*i+1)) := by
  simp only [Agrees,topWires,List.mem_map,List.mem_range,forall_exists_index,and_imp,
    forall_apply_eq_imp_iff₂,Nat.mul_div_right _ (by decide : 0<2)]
  constructor
  · intro all
    refine ⟨all 0 (by omega),all 1 (by omega),?_⟩
    intro i lo hi
    simpa [topWire,show ¬ i+1<2 by omega] using all (i+1) (by omega)
  · rintro ⟨a,b,rest⟩ j hj
    match j with
    | 0 => exact a
    | 1 => exact b
    | i+2 => exact rest (i+1) (by omega) (by omega)

theorem top_rows_iff (c : Port → Bool) (k : Nat) (pos : 0<k)
    (endsEq : c (.endpoint false)=c (.endpoint true)) :
    Agrees c (topWires (2*k)) ↔
      c (.endpoint false)=c (.seam 12 0) ∧ c (.endpoint true)=c (.seam 12 1) ∧
      boundaryRow c (2*k) 12 ∈ pairedRows k := by
  rw [top_agrees_iff _ _ pos,boundaryRow,slice_pairs]
  simp only [Nat.zero_add]
  constructor
  · rintro ⟨a,b,rest⟩
    refine ⟨a,b,fun i hi => ?_⟩
    cases i with
    | zero => exact a.symm.trans (endsEq.trans b)
    | succ i => exact rest _ (by omega) hi
  · rintro ⟨a,b,rest⟩; exact ⟨a,b,fun i _ hi => rest i hi⟩

end DiceReduction.Network
