import DiceReduction.Corner

namespace DiceReduction.Sanity
open DiceSwitch Cook Cook.Complexity

def single : Board := ⟨1,1,[1],by decide,by decide,rfl,by decide⟩
def doubleOne : Board := ⟨2,1,[1,1],by decide,by decide,rfl,by decide⟩

theorem single_yes : Solvable single :=
  ⟨[originVisit],(verify_spec ..).mp (by decide)⟩

private theorem roll_changes : ∀ (i : Fin 24) (d : RollDir),
    (d.roll (pose i)).top ≠ (pose i).top := by
  intro i d
  cases d <;> revert i <;> decide

theorem double_no : ¬ Solvable doubleOne := by
  rintro ⟨vs,r⟩
  have len : vs.length=2 := r.length_eq
  match vs with
  | a::b::tail =>
    have one (v : Visit) (hv : v∈a::b::tail) : (pose v.orientation).top=1 := by
      have mem := r.squares.mem_iff.mp (List.mem_map.mpr ⟨v,hv,rfl⟩)
      change v.square∈[(0,0),(0,1)] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rw [r.labels v hv]
      rcases mem with eq|eq <;> rw [eq] <;> rfl
    have ne (d : RollDir) (h : StepIn d a b) : False := by
      apply roll_changes a.orientation d
      rw [h.2,one a (by simp),one b (by simp)]
    rcases r.moves.1 with h|h|h|h
    · exact ne _ h
    · exact ne _ h
    · exact ne _ h
    · exact ne _ h
  | [] | [_] => simp at len

example : ¬ NPHard (fun _ => False) := by
  intro hard
  obtain ⟨f⟩ := hard _ BoardStack.recognizer
  exact (f.correct (Encoding.input single)).mp ⟨_,Encoding.readBoard_input _,single_yes⟩

example : ¬ NPHard (fun _ => True) := by
  intro hard
  obtain ⟨f⟩ := hard _ BoardStack.recognizer
  obtain ⟨_,bad,_⟩ := (f.correct []).mpr trivial
  contradiction

/-- Identity needs no transition. At time zero the head and tape already
    satisfy the output convention, even for the empty input. -/
def identityMachine : Transduction id where
  Q := Bool
  Γ := Bool
  states := Tape.Listing.bool
  alphabet := Tape.Listing.bool
  device := ⟨false,fun _ => true,fun q s => (q,s,.stay)⟩
  clock := .constant 0
  total _ := ⟨0,Nat.le_refl 0,_,.done rfl,rfl,rfl⟩

end DiceReduction.Sanity
