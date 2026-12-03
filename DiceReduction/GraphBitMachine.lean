import DiceReduction.GraphPinMap
import DiceReduction.PlaneBitMachine

namespace DiceReduction.Graph
open Plane Plane.Machine Verifier Encoding

/-- A usual successor table for a rotation system. The same pairs can be
looked up from either end, since the rotation is a permutation. -/
def SuccessorTable {n O} (r : @DiskOrder n O) (table : List (Contact O × Contact O)) : Prop :=
  ∀ a b, (a,b) ∈ table ↔ r.next a = b

theorem successor_table_exists {n O} (r : @DiskOrder n O) :
    SuccessorTable r ((allContacts O).map (fun c => (c,r.next c))) := by
  intro a b
  constructor
  · intro h
    obtain ⟨c,_,e⟩ := List.mem_map.mp h
    cases e
    rfl
  · rintro rfl
    exact List.mem_map.mpr ⟨a,contact_mem a,rfl⟩

def pairLookup {A} [DecidableEq A] (key : A) (backward : Bool) :
    List (A×A) → Proc A
  | [] => .ret key
  | (a,b)::rows =>
    if (if backward then b else a)=key then .ret (if backward then a else b)
    else .tick (fun _ => pairLookup key backward rows)

private theorem eval_pairLookup {A} [DecidableEq A] (key : A) (backward : Bool) (table : List (A×A))
    (answer : A) (present : ∃ p ∈ table, (if backward then p.2 else p.1)=key)
    (correct : ∀ p ∈ table, (if backward then p.2 else p.1)=key →
      (if backward then p.1 else p.2)=answer) :
    ∃ t ≤ table.length, Eval (pairLookup key backward table) t answer := by
  induction table with
  | nil => simp at present
  | cons p rows ih =>
    obtain ⟨a,b⟩ := p
    by_cases eq : (if backward then b else a)=key
    · have ok := correct _ List.mem_cons_self eq
      exact ⟨0,Nat.zero_le _,by simp [pairLookup,eq,ok]; exact .ret _⟩
    · obtain ⟨q,hq,hk⟩ := present
      have mem : q ∈ rows := (List.mem_cons.mp hq).resolve_left (by rintro rfl; exact eq hk)
      obtain ⟨t,ht,r⟩ := ih ⟨q,mem,hk⟩ (fun p hp => correct p (List.mem_cons_of_mem _ hp))
      exact ⟨t+1,by simp; omega,by simp [pairLookup,eq]; exact .tick r⟩

def exteriorP {n O} (table : List (@Contact n O × Contact O)) : Pin O → Proc (Pin O)
  | .even c => .call (fun _ => pairLookup c false table) (fun x => .ret (.odd x))
  | .odd c => .call (fun _ => pairLookup c true table) (fun x => .ret (.even x))

theorem eval_exterior {n O} {r : @DiskOrder n O} {table} (correct : SuccessorTable r table)
    (p : Pin O) : ∃ t ≤ table.length+2, Eval (exteriorP table p) t (exterior r p) := by
  cases p with
  | even c =>
    obtain ⟨t,ht,e⟩ := eval_pairLookup c false table (r.next c)
      ⟨(c,r.next c),(correct ..).mpr rfl,rfl⟩ (by
        intro ⟨a,b⟩ hp matchKey
        change a=c at matchKey
        subst a
        exact ((correct c b).mp hp).symm)
    exact ⟨t+0+2,by omega,Eval.call (p:=fun _ => pairLookup c false table)
      (f:=fun x => .ret (Pin.odd x)) e (.ret _)⟩
  | odd c =>
    obtain ⟨t,ht,e⟩ := eval_pairLookup c true table (prevContact r c)
      ⟨(prevContact r c,c),(correct ..).mpr (next_previous r c),rfl⟩ (by
        intro ⟨a,b⟩ hp matchKey
        change b=c at matchKey
        subst b
        exact r.inj a _ (((correct a c).mp hp).trans (next_previous r c).symm))
    exact ⟨t+0+2,by omega,Eval.call (p:=fun _ => pairLookup c true table)
      (f:=fun x => .ret (Pin.even x)) e (.ret _)⟩

theorem graph_disk_bits {n O} {r : @DiskOrder n O} {table} (correct : SuccessorTable r table)
    (ds : List (Disk (Pin O))) :
    Verifier.run bitsStep (diskBitClock (table.length+2) ds.length)
      (.assembling (.run (diskEventsP (exteriorP table) ds) .nil)) =
      some (diskBits (exterior r) ds) := by
  obtain ⟨_,bound,run⟩ := disk_bits_exec (eval_exterior correct) ds
  exact run.within bound

end DiceReduction.Graph
