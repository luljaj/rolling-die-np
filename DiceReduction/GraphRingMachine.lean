import DiceReduction.GraphBitMachine

namespace DiceReduction.Graph
open Plane Plane.Machine Verifier

def ringPairs {A} : List A → List (A×A)
  | [] => []
  | a::xs => (a::xs).zip (xs++[a])

theorem ringPairs_length {A} (xs : List A) : (ringPairs xs).length = xs.length := by
  cases xs <;> simp [ringPairs]

private def linkP {A} (first prev : A) : List A → List (A×A) → Proc (List (A×A))
  | [], tail => .ret ((prev,first)::tail)
  | a::xs, tail => .call (fun _ => linkP first a xs tail) fun result => .ret ((prev,a)::result)

private theorem eval_link {A} (first prev : A) (xs : List A) (tail : List (A×A)) :
    Eval (linkP first prev xs tail) (2*xs.length) (((prev::xs).zip (xs++[first]))++tail) := by
  induction xs generalizing prev with
  | nil => exact .ret _
  | cons a xs ih => simpa [Nat.mul_add] using (Eval.call (p:=fun _ => linkP first a xs tail)
      (f:=fun result => .ret ((prev,a)::result)) (ih a) (.ret _))

def ringsP {A} : List (List A) → Proc (List (A×A))
  | [] => .ret []
  | []::rows => .tick fun _ => ringsP rows
  | (a::xs)::rows => .call (fun _ => ringsP rows) fun tail => linkP a a xs tail

theorem eval_rings {A} (rows : List (List A)) :
    ∃ t ≤ 2*rows.flatten.length+rows.length, Eval (ringsP rows) t (rows.flatMap ringPairs) := by
  induction rows with
  | nil => exact ⟨0,Nat.zero_le _,.ret _⟩
  | cons row rows ih =>
    obtain ⟨t,ht,ev⟩ := ih
    cases row with
    | nil => exact ⟨t+1,by simp at ht ⊢; omega,.tick ev⟩
    | cons a xs =>
      exact ⟨t+2*xs.length+2,by simp at ht ⊢; omega,
        Eval.call (p:=fun _ => ringsP rows) (f:=fun tail => linkP a a xs tail) ev (eval_link ..)⟩

private theorem next_row {n O} (L : @DiskLists n O) (d : Vertex n) :
    ringPairs (L.ring d) = (L.ring d).map (fun c => (c,L.next c)) := by
  cases eq : L.ring d with
  | nil => rfl
  | cons a xs =>
    apply List.ext_getElem
    · simp [ringPairs]
    · intro i h _
      have atNext := L.next_at d i (by simpa [eq,ringPairs] using h)
      simp only [eq] at atNext
      have hi : i < xs.length+1 := by simpa [ringPairs] using h
      simp only [ringPairs,List.getElem_zip,List.getElem_map,Prod.mk.injEq,true_and]
      rw [atNext]
      by_cases small : i < xs.length
      · simp only [Nat.mod_eq_of_lt (show i+1 < (a::xs).length by simp; omega),
          List.getElem_append_left small,List.getElem_cons_succ]
      · have same : i = xs.length := by omega
        subst i
        simp [List.getElem_append_right]

private theorem vertex_listed {n} (v : Vertex n) : v ∈ vertices n := by
  have finMem {k} (i : Fin k) : i ∈ List.finRange k := List.mem_ofFn.mpr ⟨i,rfl⟩
  cases v <;> simp [vertices,finMem]

def rings {n O} (L : @DiskLists n O) := (vertices n).map L.ring

theorem table_of_rings {n O} (L : @DiskLists n O) :
    SuccessorTable L.order ((rings L).flatMap ringPairs) := by
  intro a b
  constructor
  · intro member
    obtain ⟨row,hr,hp⟩ := List.mem_flatMap.mp member
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hr
    rw [next_row] at hp
    obtain ⟨c,_,eq⟩ := List.mem_map.mp hp
    cases eq
    rfl
  · rintro rfl
    apply List.mem_flatMap.mpr
    refine ⟨L.ring (disk a),List.mem_map.mpr ⟨_,vertex_listed _,rfl⟩,?_⟩
    rw [next_row]
    exact List.mem_map.mpr ⟨a,(L.belongs _ _).mpr rfl,rfl⟩

theorem ring_table_size {A} (rows : List (List A)) :
    (rows.flatMap ringPairs).length = rows.flatten.length := by
  induction rows with
  | nil => rfl
  | cons a rows ih => simp [ih,ringPairs_length]

def ringInitial {n O} (rows : List (List (@Contact n O))) (ds : List (Disk (Pin O))) : DiskBitState :=
  .assembling (.run (.call (fun _ => ringsP rows)
    (fun table => diskEventsP (exteriorP table) ds)) .nil)

def ringBitClock (contacts rows disks : Nat) :=
  2*contacts+rows+2+diskBitClock (contacts+2) disks

/-- Starting from the explicitly supplied cyclic incidence lists, this
machine builds its own forward/backward mate table and prints the board. -/
theorem ring_bits_exec {n O} (L : @DiskLists n O) (ds : List (Disk (Pin O))) :
    ∃ t ≤ ringBitClock (rings L).flatten.length (rings L).length ds.length,
      Executes bitsStep (ringInitial (rings L) ds) t (diskBits (exterior L.order) ds) := by
  let rows := rings L
  have tab := table_of_rings L
  obtain ⟨s,hs,table⟩ := eval_rings rows
  obtain ⟨e,he,emit⟩ := eval_disk_events (eval_exterior tab) ds
  change e ≤ eventClock ((rows.flatMap ringPairs).length+2) ds.length at he
  rw [ring_table_size] at he
  have run := (Eval.call (p:=fun _ => ringsP rows) (f:=fun t => diskEventsP (exteriorP t) ds)
    table emit).exec
  cases h : compileDisks (exterior L.order) ds with
  | none =>
    rw [h] at run
    refine ⟨s+e+2+1,?_,?_⟩
    · exact (show s+e+2+1 ≤ ringBitClock rows.flatten.length rows.length ds.length by
        unfold ringBitClock diskBitClock; omega)
    · simpa [ringInitial,rows,diskBits,h] using fail_lift run
  | some cs =>
    rw [h] at run
    obtain ⟨k,hk,pr⟩ := Printer.board_machine (cs.flatMap Macro.events)
    have bound := Nat.le_trans hk (strip_mono (compiled_size h))
    refine ⟨k+(s+e+2+1),?_,?_⟩
    · exact (show k+(s+e+2+1) ≤ ringBitClock rows.flatten.length rows.length ds.length by
        unfold ringBitClock diskBitClock; omega)
    · simpa [ringInitial,rows,diskBits,h] using assemble_lift run (print_lift pr)

end DiceReduction.Graph
