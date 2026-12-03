import DiceReduction.PlesnikRouted
import DiceReduction.GraphPinMap

namespace DiceReduction.Plesnik.Layout

/-- Swap indices for bringing the item at offset `distance` to the front of
the suffix beginning at `position`, listed in their execution order. -/
def swapIndices (position distance : Nat) : List Nat :=
  (List.range distance).reverse.map (position + ·)

theorem bubble_eq_reverse_range (k : Nat) : bubble k = (List.range k).reverse := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bubble,ih,List.range_succ_eq_map,List.reverse_cons,List.map_reverse]

def remaining [DecidableEq A] (xs seen : List A) := xs.filter fun a => decide (a ∉ seen)

private theorem remaining_cons [DecidableEq A] (xs : List A) (nd : xs.Nodup) (t : A) (ps : List A) :
    remaining xs (t::ps) = remaining (xs.erase t) ps := by
  rw [nd.erase_eq_filter]
  simp only [remaining,List.filter_filter]
  apply List.filter_congr
  intro i _
  by_cases h : i=t <;> simp [h, Ne.symm, Bool.and_comm]

/-- Every phase can be emitted independently from the original input and
target orders. Erased arrays and the history of previous swaps are unnecessary
for computing the next swap index. -/
def indexedSwaps [DecidableEq A] (xs ys : List A) : List Nat :=
  (List.finRange ys.length).flatMap fun i =>
    swapIndices i.val ((remaining xs (ys.take i.val)).idxOf (ys.get i))

theorem indexedSwaps_eq [DecidableEq A] (xs ys : List A) (nd : xs.Nodup) :
    indexedSwaps xs ys = reorder xs ys := by
  induction ys generalizing xs with
  | nil => rfl
  | cons t ys ih =>
    unfold indexedSwaps
    simp only [List.length_cons]
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, reorder, bubble_eq_reverse_range]
    congr 1
    · simp [swapIndices, remaining, show xs.filter (fun _ => true) = xs from
        List.filter_eq_self.mpr (fun _ _ => rfl)]
    · rw [← ih (xs.erase t) (nd.erase t), indexedSwaps,List.map_flatMap]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro i _
      simp [Function.comp_def, swapIndices, remaining_cons xs nd, List.map_map,
        Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]

theorem occurrences_distinct (F : Formula n) : (occurrences F).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => ?_, ?_⟩
  · exact (Graph.fin_unique 3).map (i,·) (fun _ _ diff eq => diff (congrArg Prod.snd eq))
  · apply (Graph.fin_unique F.length).imp
    intro i j ne x hx y hy eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq)

theorem schedule_eq_indexed (F : Formula n) :
    schedule F = indexedSwaps (occurrences F) (grouped F) :=
  (indexedSwaps_eq _ _ (occurrences_distinct F)).symm

private theorem shifted_route (us : List Nat) (pre xs : List A) :
    route (us.map (pre.length + ·)) (pre ++ xs) = pre ++ route us xs := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    have bump : us.map ((a::pre).length + ·) = (us.map (pre.length + ·)).map (·+1) := by
      simp [List.map_map, Function.comp_def, Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
    rw [bump,List.cons_append,route_keep,ih]
    rfl

private theorem partial_bubble (pre near : List A) (v : A) (post : List A) :
    route ((bubble (pre.length+near.length)).take near.length)
      (pre ++ near ++ v::post) = pre ++ v::(near ++ post) := by
  rw [bubble_eq_reverse_range,List.range_add,List.reverse_append]
  have len : (((List.range near.length).map (pre.length+·)).reverse).length=near.length := by simp
  rw [List.take_append_of_le_length (Nat.le_of_eq len.symm),
    List.take_of_length_le (Nat.le_of_eq len), ←List.map_reverse,List.append_assoc,shifted_route,
    ←bubble_eq_reverse_range,bubble_route]

/-- The order at an arbitrary slab from the two endpoint lists. Complete target
items are emitted directly. At most one item is partway through a bubble. -/
def orderAfter [DecidableEq A] (xs : List A) (k : Nat) : List A → List A
  | [] => xs
  | t::ts =>
    let d := xs.idxOf t
    if k < d then xs.take (d-k) ++ t :: ((xs.erase t).drop (d-k))
    else t :: orderAfter (xs.erase t) (k-d) ts

theorem route_take_reorder [DecidableEq A] (xs ys : List A) (per : xs.Perm ys) (k : Nat) :
    route ((reorder xs ys).take k) xs = orderAfter xs k ys := by
  induction ys generalizing xs k with
  | nil => simp [reorder,route,orderAfter]
  | cons t ts ih =>
    have mem := per.mem_iff.mpr (List.mem_cons_self (a:=t) (l:=ts))
    obtain ⟨before,after,split,erase,dist⟩ := locate xs t mem
    by_cases small : k < xs.idxOf t
    · rw [orderAfter,if_pos small,reorder,List.take_append_of_le_length (by rw [bubble_len]; omega)]
      let cut := before.length-k
      let pre := before.take cut
      let near := before.drop cut
      have nearLen : near.length=k := by simp [near,cut]; omega
      have parts : pre++near=before := List.take_append_drop ..
      have sumLen := congrArg List.length parts
      simp only [List.length_append] at sumLen
      rw [dist,erase,split]
      have keep : (before++t::after).take cut=pre := List.take_append_of_le_length (Nat.sub_le _ _)
      have tail : (before++after).drop cut=near++after := by
        exact List.drop_append_of_le_length (Nat.sub_le _ _)
      rw [keep,tail,←sumLen,←nearLen]
      simpa only [parts] using partial_bubble pre near t after
    · have rest : (xs.erase t).Perm ts := ((List.perm_cons_erase mem).symm.trans per).cons_inv
      rw [orderAfter,if_neg small,reorder,List.take_append_eq_append_take,bubble_len,
        List.take_of_length_le (by rw [bubble_len]; omega),route_append]
      have finish : route (bubble (xs.idxOf t)) xs=t::xs.erase t := by
        rw [dist,erase,split]; exact bubble_route ..
      rw [finish,←List.map_take,route_keep,ih _ rest]

theorem orderAt_eq_indexed (F : Formula n) (k : Nat) :
    orderAt F k = orderAfter (occurrences F) k (grouped F) :=
  route_take_reorder _ _ (grouped_perm F).symm _

end DiceReduction.Plesnik.Layout
