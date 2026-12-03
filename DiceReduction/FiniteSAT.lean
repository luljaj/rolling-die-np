import DiceReduction.ThreeCNF
import DiceReduction.PlesnikFormula

namespace DiceReduction.Cook

def names (cs : List (Triple A)) := cs.flatMap fun c => (List.ofFn c).map Prod.fst

theorem name_mem {cs : List (Triple A)} {c : Triple A} (hc : c∈cs) (i : Fin 3) :
    (c i).1 ∈ names cs := List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩⟩

def nameIndex [DecidableEq A] (keys : List A) (a : A) : Fin (keys.length+1) :=
  ⟨keys.idxOf a,by
    by_cases h : a∈keys
    · exact Nat.lt_succ_of_lt (List.idxOf_lt_length h)
    · simp [List.idxOf_eq_length h]⟩

theorem name_value [DecidableEq A] (keys : List A) {a : A} (h : a∈keys) :
    keys[(nameIndex keys a).val]?=some a := by
  change keys[keys.idxOf a]?=some a
  induction keys with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : x=a
    · simp [eq]
    · have mem : a∈xs := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      simpa [List.idxOf_cons,beq_eq_false_iff_ne.mpr eq] using ih mem

def number [DecidableEq A] (cs : List (Triple A)) : Plesnik.Formula ((names cs).length+1) :=
  cs.map fun c i => withSign (nameIndex (names cs)) (c i)

theorem number_sat [DecidableEq A] (cs : List (Triple A)) :
    (∃ v, models3 v cs) ↔ ∃ v, Plesnik.satisfies v (number cs) := by
  constructor
  · rintro ⟨v,ok⟩
    let assign := fun i : Fin ((names cs).length+1) => (((names cs)[i.val]?).map v).getD false
    refine ⟨assign,?_⟩
    intro c hc
    obtain ⟨orig,mem,rfl⟩ := List.mem_map.mp hc
    obtain ⟨i,h⟩ := ok _ mem
    exact ⟨i,by simpa [assign,withSign,name_value _ (name_mem mem i)] using h⟩
  · rintro ⟨v,ok⟩
    exact ⟨v ∘ nameIndex (names cs),fun c hc => ok _ (List.mem_map_of_mem hc)⟩

def sat3 [DecidableEq A] (F : CNF A) := number (toTriplesAux 0 F)

theorem sat3_iff [DecidableEq A] (F : CNF A) :
    (∃ v, models v F) ↔ ∃ v, Plesnik.satisfies v (sat3 F) :=
  (toTriples_sat F).trans (number_sat _)

theorem names_length (cs : List (Triple A)) : (names cs).length=3*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [names] at ih ⊢; omega

theorem sat3_size [DecidableEq A] (F : CNF A) :
    (sat3 F).length=3*(F.map List.length).sum+2*F.length := by
  simpa [sat3,number] using triples_length 0 F

end DiceReduction.Cook
