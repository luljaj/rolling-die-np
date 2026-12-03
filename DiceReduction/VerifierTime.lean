import DiceReduction.VerifierCheck

namespace DiceReduction.Verifier
open Encoding

private theorem dup_runs (g : Grid) (v : Visit) (seen : List Square) (left : Nat)
    (vs : List Visit) (ps : List Square) (fresh : v.square ∉ ps)
    (rest : Executes checkStep (.visits g (some v) (v.square::seen) left vs) n true) :
    Executes checkStep (.dup g v seen left vs ps) (n+ps.length+1) true := by
  induction ps with
  | nil => exact .more rfl rest
  | cons p ps ih =>
    have ne : p ≠ v.square := fun eq => fresh (List.mem_cons.mpr (.inl eq.symm))
    have tail := ih (fun h => fresh (List.mem_cons_of_mem _ h))
    exact .more (by simp [checkStep,ne]) tail

private theorem seek_runs (g : Grid) (v : Visit) (seen : List Square) (left : Nat)
    (vs : List Visit) (ds : List Nat) (j : Nat) (label : ds[j]? = some (top v))
    (rest : Executes checkStep (.dup g v seen left vs seen) n true) :
    ∃ k ≤ n+ds.length, Executes checkStep (.seek g v seen left vs ds j) k true := by
  induction ds generalizing j with
  | nil => simp at label
  | cons d ds ih =>
    cases j with
    | zero =>
      simp at label
      exact ⟨n+1,by simp,.more (by simp [checkStep,label]) rest⟩
    | succ j =>
      obtain ⟨k,hk,run⟩ := ih j (by simpa using label)
      exact ⟨k+1,by simp; omega,.more rfl run⟩

private theorem visits_run (g : Grid) (p : Option Visit) (seen : List Square)
    (left : Nat) (vs : List Visit) (valid : good g p seen left vs = true) :
    ∃ k ≤ 1 + vs.length * (g.ds.length + seen.length + vs.length + 4),
      Executes checkStep (.visits g p seen left vs) k true := by
  induction vs generalizing p seen left with
  | nil =>
    cases left with
    | zero => exact ⟨1,by simp,.done rfl⟩
    | succ k => simp [good] at valid
  | cons v vs ih =>
    cases left with
    | zero => simp [good] at valid
    | succ left =>
      simp only [good,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at valid
      obtain ⟨⟨⟨⟨inb,prev⟩,label⟩,absent⟩,tail⟩ := valid
      have fresh : v.square ∉ seen := (not_congr List.contains_iff_mem).mp (Bool.eq_false_iff.mp absent)
      obtain ⟨k,hk,rest⟩ := ih _ _ _ tail
      have dr := dup_runs g v seen left vs seen fresh rest
      obtain ⟨j,hj,sr⟩ := seek_runs g v seen left vs g.ds (offset g v) label dr
      refine ⟨j+1,?_,.more (by simp [checkStep,inb,prev]) sr⟩
      simp only [List.length_cons] at hk ⊢
      rw [show g.ds.length + (seen.length+1) + vs.length + 4 =
          g.ds.length + seen.length + (vs.length+1) + 4 by omega] at hk
      rw [Nat.succ_mul]
      omega

private theorem board_run (g : Grid) (ds : List Nat) (vs : List Visit)
    (valid : ∀ d ∈ ds, goodDigit d = true)
    (tail : Executes checkStep (.visits g none [] (g.height*g.width) vs) n true) :
    Executes checkStep (.board g ds ds.length vs) (n+ds.length+1) true := by
  induction ds with
  | nil => exact .more rfl tail
  | cons d ds ih =>
    have hd := valid d List.mem_cons_self
    exact .more (by simp [checkStep,hd]) (ih fun x h => valid x (List.mem_cons_of_mem _ h))

def checkFuel (n : Nat) := n*(2*n+4)+n+3

theorem check_complete_digits {b : Board} {vs : List Visit} (r : Route b vs)
    (size : b.digits.length ≤ n) :
    run checkStep (checkFuel n) (.init (b.height::b.width::b.digits) vs) = some true := by
  have goodRoute := (core_correct b vs).mpr r
  obtain ⟨k,hk,rest⟩ := visits_run (Grid.ofBoard b) none [] _ vs goodRoute
  have body := board_run (Grid.ofBoard b) b.digits vs
    (fun d hd => by simp [goodDigit,b.valid d hd]) rest
  have start : checkStep (.init (b.height::b.width::b.digits) vs) =
      .inr (.board (Grid.ofBoard b) b.digits b.digits.length vs) := by
    simp [checkStep,Grid.ofBoard,b.height_pos,b.width_pos,b.size_eq]
  apply (Executes.more start body).within
  -- The clock depends on the number of cells, regardless of their face labels.
  simp only [Grid.ofBoard,List.length_nil,Nat.add_zero,r.length_eq] at hk
  have bound := Nat.mul_le_mul size
    (show b.digits.length+b.digits.length+4 ≤ 2*n+4 by omega)
  unfold checkFuel
  omega

theorem check_complete {b : Board} {vs : List Visit} (r : Route b vs)
    (room : (input b).length ≤ n) :
    run checkStep (checkFuel n) (.init (b.height::b.width::b.digits) vs) = some true :=
  check_complete_digits r (Nat.le_trans (input_bounds b).1 room)

end DiceReduction.Verifier
