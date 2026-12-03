import DiceReduction.PlesnikDirect

namespace DiceReduction.Plesnik.Layout
open SlotGraph Base

/-- Bottom-to-top order of the occurrence wires after the first k swaps. -/
def orderAt (F : Formula n) (k : Nat) := route ((schedule F).take k) (occurrences F)

def columns (F : Formula n) : Nat :=
  let h := (schedule F).length
  if h%2=0 then h+1 else h

theorem columns_info (F : Formula n) :
    0<columns F ∧ (schedule F).length≤columns F ∧ columns F≤(schedule F).length+1 ∧ columns F%2=1 := by
  dsimp only [columns]; split <;> omega

theorem final_order (F : Formula n) : orderAt F (columns F)=grouped F := by
  rw [orderAt,List.take_of_length_le (columns_info F).2.1]
  exact (occurrence_schedule F).1

private theorem order_all (F : Formula n) (k : Nat) (o : Occurrence F) : o∈orderAt F k :=
  (route_perm _ _).mem_iff.mpr (occurrences_all F o)

private theorem order_len (F : Formula n) (k : Nat) : (orderAt F k).length=3*F.length := by
  rw [orderAt,(route_perm _ _).length_eq]
  simp [occurrences,List.length_flatMap,List.map_const',Nat.mul_comm]

/-- There is a column after each swap, plus an identity column when needed
    to end with a downward relay traversal. Relay stations are listed in
    the host cycle's actual order: first column top-to-bottom, next
    bottom-to-top, continuing in alternation. -/
def serpent (F : Formula n) (j : Fin (columns F)) :=
  if j.val%2=0 then (orderAt F (j.val+1)).reverse else orderAt F (j.val+1)

def relayNames (F : Formula n) : List (Fin (columns F) × Occurrence F) :=
  (List.finRange (columns F)).flatMap (fun j => (serpent F j).map (j,·))

theorem relay_count (F : Formula n) : (relayNames F).length=columns F*(3*F.length) := by
  have row (j) : (serpent F j).length=3*F.length := by
    dsimp [serpent];split <;> simp [order_len]
  simp [relayNames,List.length_flatMap,row,List.map_const',Nat.mul_comm]

abbrev Name (F : Formula n) := Base.Branch F.length (relayNames F).length n

private theorem lookup_idx {A : Type} [BEq A] [LawfulBEq A] {a : A} {xs : List A} (mem : a∈xs) :
    xs[xs.idxOf a]?=some a := by
  classical
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : x=a
    · subst x;simp
    · simpa [List.idxOf_cons,beq_eq_false_iff_ne.mpr eq] using ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))

def relayId (F : Formula n) (j : Fin (columns F)) (o : Occurrence F) : Fin (relayNames F).length :=
  ⟨(relayNames F).idxOf (j,o),List.idxOf_lt_length (List.mem_flatMap.mpr
    ⟨j,List.mem_ofFn.mpr ⟨_,rfl⟩,List.mem_map.mpr ⟨o,by unfold serpent;split <;> simp [order_all],rfl⟩⟩)⟩

theorem relay_lookup (F : Formula n) (j : Fin (columns F)) (o : Occurrence F) :
    (relayNames F)[(relayId F j o).val]=(j,o) := by
  apply Option.some.inj
  rw [←List.getElem?_eq_getElem (l:=relayNames F) (h:=(relayId F j o).isLt)]
  change (relayNames F)[(relayNames F).idxOf (j,o)]?=some (j,o)
  apply lookup_idx
  apply List.mem_flatMap.mpr
  exact ⟨j,List.mem_ofFn.mpr ⟨_,rfl⟩,List.mem_map.mpr ⟨o,by unfold serpent;split <;> simp [order_all],rfl⟩⟩

def prior (F : Formula n) (j : Fin (columns F)) (o : Occurrence F) : Name F :=
  if h:j.val=0 then .literal o.1 o.2 else .relay (relayId F ⟨j.val-1,by omega⟩ o)

def lastCol (F : Formula n) : Fin (columns F) := ⟨columns F-1,by have := (columns_info F).1;omega⟩

def spanLink (F : Formula n) (j : Fin (columns F)) (o : Occurrence F) : Coupling (Name F) :=
  ((prior F j o,false),(.relay (relayId F j o),true))

def fanLink (F : Formula n) (o : Occurrence F) : Coupling (Name F) :=
  ((.relay (relayId F (lastCol F) o),false),(.variable (target F o).1 (target F o).2,true))

/-- The lower occurrence of the one crossed pair supplies the vertical
    coupling of the rotated Figure 5 patch. Other lanes install single XORs. -/
def slabOps (flipUpper : Bool) (join : A→Coupling V) : Option Nat→List A→List (Patch V)
  | some 0,a::b::tail => .crossing (join a) (if flipUpper then (join b).swap else join b)::tail.map (fun x=>.single (join x))
  | some (k+1),a::tail => .single (join a)::slabOps flipUpper join (some k) tail
  | _,xs => xs.map (fun x=>.single (join x))

private theorem flip_agrees {p : V→Bool} (c : Coupling V) : agrees p c.swap ↔ agrees p c := by
  unfold agrees
  by_cases a : selected p c.1 <;> by_cases b : selected p c.2 <;> simp [a,b]

private theorem slab_sem {p : V→Bool} (flip : Bool) (join : A→Coupling V) (k : Option Nat) (xs : List A) :
    (∀ op∈slabOps flip join k xs,op.Satisfied p) ↔ ∀ a∈xs,agrees p (join a) := by
  match k,xs with
  | none,_ | some 0,[] | some 0,[_] | some (_+1),[] =>
    simp [slabOps,Patch.Satisfied]
  | some 0,a::b::tail => cases flip <;> simp [slabOps,Patch.Satisfied,flip_agrees,and_assoc]
  | some (n+1),a::tail =>
    simp only [slabOps,List.forall_mem_cons]
    exact and_congr Iff.rfl (slab_sem flip join (some n) tail)

private theorem slab_valid (flip : Bool) (join : A→Coupling V) (different : ∀ a,(join a).1≠(join a).2)
    (k : Option Nat) (xs : List A) : ∀ op∈slabOps flip join k xs,op.Valid := by
  match k,xs with
  | none,_ | some 0,[] | some 0,[_] | some (_+1),[] | some 0,_::_::_ =>
    simp [slabOps,Patch.Valid,different]
  | some (n+1),a::tail => exact List.forall_mem_cons.mpr ⟨different a,slab_valid flip join different (some n) tail⟩

/-- Attach slabs in left-to-right order. Each slab processes the occurrence
    lanes bottom-to-top. Install the final fan in reverse target bucket order:
    each newly inserted connector touches the shared variable slot immediately
    after its source, so the exposed fan ports end up in forward vertical order.
    Finish with the variable complement lines and the fresh pair's line. -/
def routedProgram (F : Formula n) : List (Patch (Name F)) :=
  ((List.finRange (columns F)).flatMap fun j =>
    slabOps (j.val%2==0) (spanLink F j) ((schedule F)[j.val]?) (orderAt F j.val)) ++
    ((grouped F).reverse.map fun o=>.single (fanLink F o)) ++
    ((List.finRange n).map fun x=>.single (variableLink x)) ++ [.single spareLink]

theorem routed_valid (F : Formula n) : ∀ op∈routedProgram F,op.Valid := by
  intro op stored
  simp only [routedProgram,List.mem_append,List.mem_map,List.mem_singleton,List.mem_flatMap] at stored
  rcases stored with ((⟨j,_,sj⟩|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)|rfl
  · exact slab_valid _ _ (fun o eq => Bool.noConfusion (congrArg Prod.snd eq)) _ _ op sj
  all_goals intro eq; cases eq

private theorem opposite_slot (p : A→Bool) (u v : A) :
    agrees p ((u,false),(v,true)) ↔ p u=p v := by
  dsimp [agrees,selected]
  cases p u <;> cases p v <;> decide

def RoutedLinks (F : Formula n) (p : Name F→Bool) : Prop :=
  (∀ j o,p (prior F j o)=p (.relay (relayId F j o))) ∧
  (∀ o,p (.relay (relayId F (lastCol F) o))=p (.variable (target F o).1 (target F o).2)) ∧ VarConsistency p

theorem program_checks (F : Formula n) (p : Name F→Bool) :
    (∀ op∈routedProgram F,op.Satisfied p) ↔ RoutedLinks F p := by
  simp only [routedProgram,List.forall_mem_append,List.forall_mem_map,List.forall_mem_singleton,
    List.forall_mem_flatMap]
  have bridge (j : Fin (columns F)) : (∀ op∈slabOps (j.val%2==0) (spanLink F j) ((schedule F)[j.val]?) (orderAt F j.val),op.Satisfied p)
      ↔ ∀ o∈orderAt F j.val,p (prior F j o)=p (.relay (relayId F j o)) := by
    rw [slab_sem]; simp only [spanLink,opposite_slot]
  constructor
  · rintro ⟨⟨⟨slab,fan⟩,var⟩,dummy⟩
    refine ⟨fun j o=>(bridge j).mp (slab j (List.mem_ofFn.mpr ⟨_,rfl⟩)) o (order_all F _ _),
      fun o=>(opposite_slot _ _ _).mp (fan o (List.mem_reverse.mpr ((grouped_perm F).mem_iff.mpr (occurrences_all F o)))),
      fun x=>(variable_link_iff _ _).mp (var x (List.mem_ofFn.mpr ⟨_,rfl⟩)),(spare_link_iff _).mp dummy⟩
  · rintro ⟨slab,fan,var,dummy⟩
    exact ⟨⟨⟨fun j _=>(bridge j).mpr (fun o _=>slab j o),fun o _=>(opposite_slot _ _ _).mpr (fan o)⟩,
        fun x _=>(variable_link_iff _ _).mpr (var x)⟩,(spare_link_iff _).mpr dummy⟩

theorem routed_modes (F : Formula n) :
    (∃ p : Name F→Bool,ClausesHold p ∧ RoutedLinks F p) ↔ ∃ v,satisfies v F := by
  rw [←formula_modes F (relayNames F).length]
  constructor
  · rintro ⟨p,h,slab,fan,var⟩
    have carry (k : Nat) (hk : k<columns F) (o : Occurrence F) :
        p (.literal o.1 o.2)=p (.relay (relayId F ⟨k,hk⟩ o)) := by
      induction k with
      | zero => simpa [prior] using slab ⟨0,hk⟩ o
      | succ k ih =>
        exact (ih (by omega)).trans (by simpa [prior] using slab ⟨k+1,hk⟩ o)
    exact ⟨p,h,fun o=>(carry _ (lastCol F).isLt o).trans (fan o),var⟩
  · rintro ⟨p,h,links,var⟩
    let q : Name F→Bool
      | .relay i => let o := ((relayNames F)[i.val]).2; p (.literal o.1 o.2)
      | x => p x
    have relay (j) (o) : q (.relay (relayId F j o))=p (.literal o.1 o.2) := by simp [q,relay_lookup]
    refine ⟨q,h,?_,?_,var⟩
    · intro j o
      rw [relay]; unfold prior;split <;> first | rfl | exact relay _ _
    · intro o
      exact (relay _ o).trans (links o)

def routedGraph (F : Formula n) := patchProgram (base F.length (relayNames F).length n) vertex (routedProgram F)

set_option maxHeartbeats 2000000 in
theorem routed_hamiltonian (F : Formula n) :
    Graph.HamiltonianCycle (routedGraph F).graph.adj (routedGraph F).graph.root ↔ ∃ v,satisfies v F := by
  exact (graph_iff_modes (m:=F.length) (r:=(relayNames F).length) (n:=n) (routedProgram F) (routed_valid F)).trans
    ((exists_congr (fun p => and_congr_right (fun _=>program_checks F p))).trans (routed_modes F))

end DiceReduction.Plesnik.Layout
