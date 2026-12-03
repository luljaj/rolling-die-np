import DiceReduction.NetworkShapes
import DiceReduction.NetworkColors

namespace DiceReduction.Network
open DiceSwitch Printer Strip

def lanes (y : Nat) (xs : List Nat) : List Port := xs.map (Port.seam y)
def rowPorts (w y : Nat) : List Port := lanes y (List.range w)

theorem count_nodup {α : Type} [DecidableEq α] {xs : List α} (nd : xs.Nodup) (x : α) :
    xs.count x = if x ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    by_cases eq : v=x
    · subst v; simp [List.count_cons,List.count_eq_zero.mpr out]
    · simp [List.count_cons,eq,Ne.symm eq,ih tail]

@[simp] theorem ends_append (a b : List Wire) : ends (a++b) = ends a ++ ends b := by
  simp [ends]

private theorem regroup {α : Type} [DecidableEq α] (a b c d : List α) :
    ((a++b)++(c++d)).Perm ((a++c)++(b++d)) := by
  apply List.perm_iff_count.mpr
  intro x; simp only [List.count_append]; omega

theorem through_ends (start h : Nat) (xs : List Nat) :
    (ends (xs.map (through start h))).Perm (lanes start xs ++ lanes (start+h) xs) := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons i xs ih =>
    have p := ih.cons (.seam (start+h) i) |>.cons (.seam start i)
    apply p.trans
    apply List.Perm.cons
    exact List.perm_middle.symm

private theorem combine_groups {x z u v : List Port} {ws ms : List Wire}
    (a : (ends ws).Perm (x++z)) (b : (ends ms).Perm (u++v)) :
    (ends (ws++ms)).Perm ((x++u)++(z++v)) := by
  rw [ends_append]
  exact (a.append b).trans (regroup _ _ _ _)

private theorem rigid_cols (w a : Nat) (fits : a+2≤w) :
    ([a,a+1] ++ (List.range w).filter (fun x => x != a && x != a+1)).Perm (List.range w) := by
  let test := fun x : Nat => x==a || x==a+1
  have sub : ((List.range w).filter test).Perm [a,a+1] := by
    have n1 := (List.nodup_range (n:=w)).filter test
    have n2 : [a,a+1].Nodup := by simp
    apply List.perm_iff_count.mpr
    intro x
    rw [count_nodup n1,count_nodup n2]
    have h : x ∈ (List.range w).filter test ↔ x ∈ [a,a+1] := by simp [test]; omega
    simp only [h]
  have all := List.filter_append_perm (p:=test) (l:=List.range w)
  simpa [test,Bool.not_or] using (sub.symm.append_right _).trans all

theorem rigid_ends (w start a : Nat) (fits : a+2≤w) :
    (ends (rigidWires w start a)).Perm (rowPorts w start ++ rowPorts w (start+16)) := by
  let ext := (List.range w).filter (fun x => x != a && x != a+1)
  have act : (ends ([⟨.seam start a,.seam start (a+1)⟩,
      ⟨.seam (start+16) a,.seam (start+16) (a+1)⟩] : List Wire)).Perm
      (lanes start [a,a+1] ++ lanes (start+16) [a,a+1]) := List.Perm.refl _
  apply (combine_groups act (through_ends start 16 ext)).trans
  have cols := rigid_cols w a fits
  exact (by simpa [lanes,rowPorts,ext] using
    (cols.map (Port.seam start)).append (cols.map (Port.seam (start+16))))

private theorem switch_pin_order (right : Bool) :
    ((entryPorts right).flatMap (fun i => [i,gateExit right i])).Perm
      (((List.finRange 5).map (fun x => (⟨x.val,by omega⟩ : Cell))) ++
       ((List.finRange 5).map (fun x => (⟨9-x.val,by omega⟩ : Cell)))) := by
  cases right <;> decide

theorem switch_ends (w start a : Nat) (fits : a+5≤w) (right : Bool) :
    (ends (switchWires w start a right)).Perm (rowPorts w start ++ rowPorts w (start+20)) := by
  let xs := (List.finRange 5).map (fun x => a+x.val)
  have pins := (switch_pin_order right).map (switchPort start a)
  have low (x : Fin 5) : ¬ 9-x.val < 5 := by omega
  have colLow (x : Fin 5) : 9-(9-x.val) = x.val := by omega
  have act : (ends ((entryPorts right).map fun i =>
      (⟨switchPort start a i,switchPort start a (gateExit right i)⟩ : Wire))).Perm
      (lanes start xs ++ lanes (start+20) xs) := by
    simpa [ends,List.map_flatMap,List.flatMap_map,Function.comp_def,lanes,xs,List.map_map,
      switchPort,col,low,colLow] using pins
  apply (combine_groups act (through_ends start 20 (inactiveCols w a))).trans
  have cols := Printer.columns_partition w a fits
  simpa [xs,lanes,rowPorts] using
    (cols.map (Port.seam start)).append (cols.map (Port.seam (start+20)))

theorem gate_ends (w start : Nat) (g : Gate) (fit : Fits w g) (m : Bool) :
    (ends (gateWires w start g m)).Perm (rowPorts w start ++ rowPorts w (start+span g)) := by
  cases g with
  | rigid a => exact rigid_ends _ _ _ fit
  | switch a => exact switch_ends _ _ _ fit _

private theorem row_add_two (y w : Nat) : rowPorts (w+2) y =
    rowPorts w y ++ [.seam y w,.seam y (w+1)] := by
  simp [rowPorts,lanes,List.range_succ,List.append_assoc]

theorem bottom_ends (k y : Nat) : ends (bottomWires (2*k) y) = rowPorts (2*k) y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have inc : bottomWires (2*(k+1)) y = bottomWires (2*k) y ++
        [⟨.seam y (2*k),.seam y (2*k+1)⟩] := by
      simp [bottomWires,List.range_succ]
    rw [inc,ends_append,ih,Nat.mul_succ,row_add_two]
    rfl

def endpoints : List Port := [.endpoint false,.endpoint true]

theorem top_ends (k : Nat) : (ends (topWires (2*k+2))).Perm
    (endpoints ++ rowPorts (2*k+2) 12) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have inc : topWires (2*(k+1)+2) = topWires (2*k+2) ++
        [⟨.seam 12 (2*k+2),.seam 12 (2*k+3)⟩] := by
      unfold topWires
      rw [show (2*(k+1)+2)/2+1 = ((2*k+2)/2+1)+1 by omega,List.range_succ,List.map_append]
      simp [topWire,show ¬ (2*k+2)/2+1 < 2 by omega,
        show 2*((2*k+2)/2+1-1)=2*k+2 by omega]
      simp [show ¬ k+1+1<2 by omega,Nat.mul_succ]
    rw [inc,ends_append,show 2*(k+1)+2=(2*k+2)+2 by omega,row_add_two]
    simpa [ends,List.append_assoc] using
      ih.append_right [.seam 12 (2*k+2),.seam 12 (2*k+3)]

/-- The only distinct seam rows, in strictly increasing order. -/
def cuts (y : Nat) : List Gate → List Nat
  | [] => [y]
  | g::gs => y :: cuts (y+span g) gs

theorem cuts_ge {y z : Nat} (gs : List Gate) (h : z ∈ cuts y gs) : y ≤ z := by
  induction gs generalizing y with
  | nil =>
    have eq : z=y := by simpa [cuts] using h
    omega
  | cons g gs ih =>
    rcases List.mem_cons.mp h with rfl | more
    · exact Nat.le_refl _
    · exact Nat.le_trans (by omega : y ≤ y+span g) (ih more)

theorem cuts_nodup (y : Nat) (gs : List Gate) : (cuts y gs).Nodup := by
  induction gs generalizing y with
  | nil => simp [cuts]
  | cons g gs ih =>
    apply List.nodup_cons.mpr
    refine ⟨fun h => ?_,ih _⟩
    have := cuts_ge gs h
    cases g <;> simp [span] at this <;> omega

def seamList (w y : Nat) (gs : List Gate) : List Port := (cuts y gs).flatMap (rowPorts w)

theorem body_ends (w y : Nat) (gs : List Gate) (choice : Nat → Bool)
    (fit : ∀ g ∈ gs, Fits w g) :
    (rowPorts w y ++ ends (bodyWires w choice y gs) ++ rowPorts w (y+spanSum gs)).Perm
      (seamList w y gs ++ seamList w y gs) := by
  induction gs generalizing y with
  | nil => simp [bodyWires,ends,seamList,cuts]
  | cons g gs ih =>
    have tail := ih (y+span g) (fun a ha => fit a (by simp [ha]))
    have head := gate_ends w y g (fit g (by simp)) (choice y)
    apply List.perm_iff_count.mpr
    intro p
    have base := tail.count_eq p
    have step := head.count_eq p
    simp only [seamList,List.count_append,cuts,bodyWires,ends_append,spanSum_cons,
      List.flatMap_cons] at base step ⊢
    simp only [Nat.add_assoc] at base step ⊢
    omega

theorem all_ends (w : Nat) (gs : List Gate) (choice : Nat → Bool)
    (even : w%2=0) (positive : 2≤w) (fit : ∀ g ∈ gs, Fits w g) :
    (ends (circuitWires w gs choice)).Perm
      (endpoints ++ seamList w 12 gs ++ seamList w 12 gs) := by
  have ht := top_ends (w/2-1)
  have hb := bottom_ends (w/2) (endRow gs)
  rw [show 2*(w/2-1)+2=w by omega] at ht
  rw [show 2*(w/2)=w by omega] at hb
  have full := body_ends w 12 gs choice fit
  apply List.perm_iff_count.mpr
  intro p
  have top := ht.count_eq p
  have middle := full.count_eq p
  unfold endRow at hb
  simp only [circuitWires,ends_append,hb,List.count_append,endRow] at top middle ⊢
  omega

theorem seam_mem {w y : Nat} {gs : List Gate} {p : Port} : p ∈ seamList w y gs ↔
    ∃ r ∈ cuts y gs, ∃ x, x<w ∧ .seam r x = p := by
  simp [seamList,rowPorts,lanes]

theorem seams_nodup (w y : Nat) (gs : List Gate) : (seamList w y gs).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro z _
    apply List.pairwise_map.mpr
    exact (List.nodup_range (n:=w)).imp (by intro a b h eq; cases eq; contradiction)
  · apply (cuts_nodup y gs).imp
    intro a b ne s hs t ht eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hs
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
    cases eq
    contradiction

theorem canonical_degrees {w gs choice} (even : w%2=0) (positive : 2≤w)
    (fit : ∀ g ∈ gs, Fits w g) :
    (∀ p, (ends (circuitWires w gs choice)).count p ≤ 2) ∧
    (∀ b, (ends (circuitWires w gs choice)).count (.endpoint b) = 1) := by
  have tab (p : Port) := (all_ends w gs choice even positive fit).count_eq p
  have no (b : Bool) : Port.endpoint b ∉ seamList w 12 gs := by simp [seam_mem]
  simp only [List.count_append] at tab
  constructor
  · intro p
    rw [tab p,count_nodup (seams_nodup _ _ _)]
    cases p with
    | endpoint b => cases b <;> simp [endpoints,no]
    | seam r x => simp [endpoints]; split <;> decide
  · intro b
    rw [tab,List.count_eq_zero.mpr (no b)]
    cases b <;> decide

private theorem paired_color_even (ws : List Wire) (c : Port → Bool) (h : Agrees c ws) :
    ((ends ws).filter c).length % 2 = 0 := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    have eq := h v (by simp)
    have rec := ih (fun w hw => h w (by simp [hw]))
    change ((v.first :: v.last :: ends ws).filter c).length % 2 = 0
    cases val : c v.last <;> simp [eq,val,List.filter_cons] <;> omega

/-- Adding back the virtual edge between the two cut ends preserves every
    permitted coloring. The total number of true incidences is even; each
    used seam contributes twice, so the two ends must have the same color. -/
theorem endpoint_colors {w gs choice} (even : w%2=0) (positive : 2≤w)
    (fit : ∀ g ∈ gs, Fits w g) (c : Port → Bool) (ok : Agrees c (circuitWires w gs choice)) :
    c (.endpoint false) = c (.endpoint true) := by
  have h := paired_color_even _ _ ok
  have same := ((all_ends w gs choice even positive fit).filter c).length_eq
  rw [same] at h
  simp only [List.filter_append,List.length_append,endpoints] at h
  cases a : c (.endpoint false) <;> cases b : c (.endpoint true) <;> simp_all <;> omega

end DiceReduction.Network
