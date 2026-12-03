import DiceReduction.GraphPage

namespace DiceReduction.Graph.Rotation
open DiceReduction.Graph

def onward (f : A→B) (start : B) (xs : List A) := xs.foldl (fun _ x => f x) start

theorem walk_end {A B f g s t xs} (w : @SideWalk A B f g s xs t) : onward g s xs=t := by
  induction w with | empty => rfl | step _ _ ih => exact ih

theorem reverse_walk {A B f g s t xs} (w : @SideWalk A B f g s xs t) : SideWalk g f t xs.reverse s := by
  induction w with
  | empty => exact .empty _
  | step a _ ih =>
    rw [List.reverse_cons]
    exact ih.join (.step _ (.empty _))

def spineNext {n} (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val<n then ⟨i.val+1,by omega⟩ else 0

def spinePrev {n} (i : Fin (n+1)) : Fin (n+1) :=
  if i.val=0 then Fin.last n else ⟨i.val-1,by have := i.isLt; omega⟩

@[simp] theorem next_prev {n} (i : Fin (n+1)) : spineNext (spinePrev i)=i := by
  by_cases z : i.val=0
  · simp [spinePrev,z,spineNext]; exact Fin.ext z.symm
  · have small : i.val-1<n := by have := i.isLt; omega
    apply Fin.ext; simp [spinePrev,z,spineNext,small]; omega

@[simp] theorem prev_next {n} (i : Fin (n+1)) : spinePrev (spineNext i)=i := by
  by_cases lt : i.val<n
  · apply Fin.ext; simp [spineNext,lt,spinePrev]
  · apply Fin.ext; simp [spineNext,lt,spinePrev]; have := i.isLt; omega

/-- A page divided into the sites at each successive spine vertex.
The site set names occurrences; a station may own any number of them. -/
structure PageBlocks (G A : Type) (n : Nat) where
  page : Page G A
  block : Fin (n+1)→List A
  order : (List.finRange (n+1)).flatMap block = page.word
  unique : page.word.Nodup
  covered : ∀ a, a∈page.word

namespace PageBlocks

def gap [DecidableEq A] (L : PageBlocks G A n) (k : Nat) : Option A :=
  onward L.page.after none (((List.finRange (n+1)).take k).flatMap L.block)

theorem start_gap [DecidableEq A] (L : PageBlocks G A n) : L.gap 0=none := rfl

theorem last_gap [DecidableEq A] (L : PageBlocks G A n) : L.gap (n+1)=none := by
  have run := (L.page.walks none L.page.before L.page.after (fun e he => L.page.picked L.unique he)).1
  have all : (List.finRange (n+1)).take (n+1)=List.finRange (n+1) := List.take_of_length_le (by simp)
  simp only [gap,all,L.order,walk_end run]

private theorem block_walk [DecidableEq A] (L : PageBlocks G A n) (i : Fin (n+1)) :
    SideWalk L.page.before L.page.after (L.gap i.val) (L.block i) (L.gap (i.val+1)) := by
  let idxs := List.finRange (n+1)
  have hi : i.val<idxs.length := by simp [idxs]
  have index : idxs[i.val]=i := by simp [idxs]
  have full := (L.page.walks none L.page.before L.page.after (fun e he => L.page.picked L.unique he)).1
  have split : idxs = idxs.take i.val ++ i :: idxs.drop (i.val+1) := by
    have cut := (List.take_append_drop i.val idxs).symm
    rw [List.drop_eq_getElem_cons hi,index] at cut
    exact cut
  rw [←L.order] at full
  change SideWalk _ _ _ (idxs.flatMap L.block) _ at full
  rw [split,List.flatMap_append,List.flatMap_cons] at full
  obtain ⟨s,pre,rest⟩ := full.split
  obtain ⟨t,block,post⟩ := rest.split
  have initial : L.gap i.val=s := walk_end pre
  have advance : L.gap (i.val+1)=t := by
    unfold gap
    change onward L.page.after none ((idxs.take (i.val+1)).flatMap L.block)=t
    rw [List.take_succ_eq_append_getElem hi,index,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,onward,List.foldl_append]
    change onward _ (onward _ _ _) _ = _
    rw [walk_end pre]; exact walk_end block
  simpa only [initial,advance] using block

theorem walk [DecidableEq A] (L : PageBlocks G A n) (i : Fin (n+1)) :
    SideWalk L.page.before L.page.after (L.gap i.val) (L.block i) (L.gap (spineNext i).val) := by
  have block := L.block_walk i
  by_cases lt : i.val<n
  · simpa [spineNext,lt] using block
  · have last : i.val=n := by have := i.isLt; omega
    simpa [spineNext,lt,last,L.last_gap,L.start_gap] using block

theorem used [DecidableEq A] (L : PageBlocks G A n) (a : A) :
    L.page.before a∈L.page.faces ∧ L.page.after a∈L.page.faces := by
  have present := L.covered a
  rw [←L.page.sites none] at present
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp present
  have sides := L.page.picked L.unique he
  have labels := Page.all_labels none he
  constructor
  · rw [sides.1]; rcases labels.1 with empty|⟨x,h,eqv⟩ <;> simp [Page.faces, *]
  · rw [sides.2]; rcases labels.2 with empty|⟨x,h,eqv⟩ <;> simp [Page.faces, *]

theorem gap_used [DecidableEq A] (L : PageBlocks G A n) (i : Nat) : L.gap i∈L.page.faces := by
  have advance (s : Option A) (h : s∈L.page.faces) (xs : List A) : onward L.page.after s xs∈L.page.faces := by
    induction xs generalizing s with
    | nil => exact h
    | cons x xs ih => exact ih _ (L.used x).2
  exact advance _ (by simp [Page.faces]) _

end PageBlocks
end DiceReduction.Graph.Rotation