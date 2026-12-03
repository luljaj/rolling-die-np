import DiceReduction.SeamHistory

namespace DiceReduction.Network
open Printer Strip StrandCounts

private theorem two_iff {α : Type} [DecidableEq α] {xs : List α} {a b : α}
    (nd : xs.Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (ne : a≠b) :
    xs.length=2 ↔ ∀ x ∈ xs, x=a ∨ x=b := by
  constructor
  · intro len
    match xs with
    | [] | [_] | _::_::_::_ => simp at len
    | [p,q] =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at *
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all [or_comm]
  · intro cover
    have perm : xs.Perm [a,b] := by
      apply List.perm_iff_count.mpr
      intro x
      rw [count_nodup nd,count_nodup (by simp [ne] : [a,b].Nodup)]
      have iff : x ∈ xs ↔ x ∈ [a,b] := by
        constructor
        · intro h; simpa using cover x h
        · intro h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl|rfl <;> assumption
      simp [iff]
    exact perm.length_eq

theorem history_count_iff (k : Nat) (pos : 0<k) (gs : List Gate) (choice : Nat → Bool)
    (fit : ∀ g ∈ gs, Fits (2*k) g) :
    (complete k (chosenAt choice 12 gs)).length=2 ↔ OneCircuit (circuitWires (2*k) gs choice) := by
  let ws := circuitWires (2*k) gs choice
  have ev : (2*k)%2=0 := by omega
  have wide : 2≤2*k := by omega
  have deg := canonical_degrees (choice:=choice) ev wide fit
  rw [oneCircuit_iff_monochrome _ deg.1 (deg.2 false),
    two_iff (complete_nodup ..) (const_mem _ pos gs choice fit false)
      (const_mem _ pos gs choice fit true) (const_ne _ (by omega) gs)]
  have used := all_ends (2*k) gs choice ev wide fit
  have start : 12 ∈ cuts 12 gs := by cases gs <;> simp [cuts]
  have endUsed : Port.endpoint false ∈ ends ws := used.mem_iff.mpr (by simp [endpoints])
  have seamUsed (y x : Nat) (hy : y ∈ cuts 12 gs) (hx : x<2*k) : Port.seam y x ∈ ends ws :=
    used.mem_iff.mpr (List.mem_append_right _ (seam_mem.mpr ⟨y,hy,x,hx,rfl⟩))
  constructor
  · intro only c ok
    have links := agrees_links pos ok
    have hm := (history_agrees _ pos gs choice c fit links).mpr ok
    have uniform : ∀ b : Bool, seamHistory c (2*k) gs=seamHistory (fun _ => b) (2*k) gs →
        ∀ p ∈ ends ws, c p=b := by
      intro b eq p hp
      have cells := equal_history.mp eq
      cases p with
      | seam y x =>
        have loc := used.mem_iff.mp hp
        simp only [List.mem_append,endpoints,List.mem_cons,List.mem_singleton,Port.noConfusion,
          false_or,or_self] at loc
        have inSeams : Port.seam y x ∈ seamList (2*k) 12 gs := by simpa [endpoints] using loc
        obtain ⟨_,hy,_,hx,e⟩ := seam_mem.mp inSeams
        cases e; exact cells _ hy _ hx
      | endpoint m =>
        cases m with
        | false => exact links.1.trans (cells _ start _ (by omega))
        | true => exact links.2.trans (cells _ start _ (by omega))
    intro p hp q hq
    rcases only _ hm with eq | eq <;> exact (uniform _ eq p hp).trans (uniform _ eq q hq).symm
  · intro mono h hh
    obtain ⟨c,_,rep,ok⟩ := from_history pos fit hh
    have all : h=seamHistory (fun _ => c (.endpoint false)) (2*k) gs := by
      rw [← rep,equal_history]
      exact fun y hy x hx => mono c ok _ (seamUsed y x hy hx) _ endUsed
    cases val : c (.endpoint false) <;> simp_all

end DiceReduction.Network
