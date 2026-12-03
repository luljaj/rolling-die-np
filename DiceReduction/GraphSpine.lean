import DiceReduction.GraphPageBlocks

namespace DiceReduction.Graph.Rotation
open DiceReduction.Graph

/-- Distinct darts for the two ends of every spine edge and every spoke.
Even a one-station spine is allowed, carrying a loop with two darts. -/
inductive SpineDart (n : Nat) (A B : Type) where
  | arrival (i : Fin (n+1))
  | departure (i : Fin (n+1))
  | topSite (a : A)
  | topCenter (a : A)
  | bottomSite (b : B)
  | bottomCenter (b : B)
deriving DecidableEq

namespace SpineDart

def mate : SpineDart n A B → SpineDart n A B
  | .arrival i => .departure (spinePrev i)
  | .departure i => .arrival (spineNext i)
  | .topSite a => .topCenter a
  | .topCenter a => .topSite a
  | .bottomSite a => .bottomCenter a
  | .bottomCenter a => .bottomSite a

theorem inverse (d : SpineDart n A B) : mate (mate d)=d := by cases d <;> simp [mate]
theorem proper (d : SpineDart n A B) : mate d≠d := by cases d <;> simp [mate]

end SpineDart

namespace Spine

variable {A B G H : Type} {n : Nat}

def station (U : PageBlocks G A n) (L : PageBlocks H B n) (v : Fin (n+1)) : List (SpineDart n A B) :=
  [.arrival v] ++ (U.block v).map .topSite ++ [.departure v] ++ (L.block v).reverse.map .bottomSite

def topRow (s : G×List A) : List (SpineDart n A B) := s.2.reverse.map .topCenter
def bottomRow (s : H×List B) : List (SpineDart n A B) := s.2.map .bottomCenter

def face [DecidableEq A] [DecidableEq B] (U : PageBlocks G A n) (L : PageBlocks H B n) :
    SpineDart n A B → Option A ⊕ Option B
  | .arrival i => .inr (L.gap i.val)
  | .departure i => .inl (U.gap (spineNext i).val)
  | .topSite a => .inl (U.page.before a)
  | .topCenter a => .inl (U.page.after a)
  | .bottomSite b => .inr (L.page.after b)
  | .bottomCenter b => .inr (L.page.before b)

def map [DecidableEq A] [DecidableEq B] (U : PageBlocks G A n) (L : PageBlocks H B n) :
    Map (SpineDart n A B) (Option A ⊕ Option B) where
  rings := (List.finRange (n+1)).map (station U L) ++ U.page.stars.map topRow ++ L.page.stars.map bottomRow
  mate := SpineDart.mate
  face := face U L
  faces := bothSides U.page.faces L.page.faces

private theorem station_cycle [DecidableEq A] [DecidableEq B] (U : PageBlocks G A n)
    (L : PageBlocks H B n) (v : Fin (n+1)) :
    SideCycle (face U L) (fun x=>face U L x.mate) (station U L v) := by
  let f := face U L
  let g := fun x : SpineDart n A B => f x.mate
  have start : SideWalk f g (.inr (L.gap v.val)) [.arrival v] (.inl (U.gap v.val)) := by
    simp [f,g,face,SpineDart.mate]
  have top : SideWalk f g (.inl (U.gap v.val)) ((U.block v).map .topSite)
      (.inl (U.gap (spineNext v).val)) :=
    map_walk Sum.inl SpineDart.topSite (U.walk v) (fun _ _ => rfl) (fun _ _ => rfl)
  have endTop : SideWalk f g (.inl (U.gap (spineNext v).val)) [.departure v]
      (.inr (L.gap (spineNext v).val)) := by simp [f,g,face,SpineDart.mate]
  have bot : SideWalk f g (.inr (L.gap (spineNext v).val)) ((L.block v).reverse.map .bottomSite)
      (.inr (L.gap v.val)) :=
    map_walk Sum.inr SpineDart.bottomSite (reverse_walk (L.walk v)) (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨_,((start.join top).join endTop).join bot⟩

private theorem centers [DecidableEq A] [DecidableEq B] (U : PageBlocks G A n) (L : PageBlocks H B n) :
    (∀ s∈U.page.stars, SideCycle (face U L) (fun x=>face U L x.mate) (topRow s)) ∧
    (∀ s∈L.page.stars, SideCycle (face U L) (fun x=>face U L x.mate) (bottomRow s)) := by
  have u := (U.page.walks none U.page.before U.page.after (fun e h=>U.page.picked U.unique h)).2
  have l := (L.page.walks none L.page.before L.page.after (fun e h=>L.page.picked L.unique h)).2
  constructor
  · intro s h
    exact map_cycle Sum.inl SpineDart.topCenter (u s h) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro s h
    obtain ⟨w,r⟩ := l s h
    have back := reverse_walk r
    rw [List.reverse_reverse] at back
    exact map_cycle Sum.inr SpineDart.bottomCenter ⟨w,back⟩ (fun _ _ => rfl) (fun _ _ => rfl)

def catalog (vs : List (Fin (n+1))) (as : List A) (bs : List B) : List (SpineDart n A B) :=
  vs.map .arrival ++ vs.map .departure ++ as.map .topSite ++ bs.map .bottomSite ++
  as.map .topCenter ++ bs.map .bottomCenter

private theorem station_counts [DecidableEq A] [DecidableEq B] (U : PageBlocks G A n) (L : PageBlocks H B n)
    (vs : List (Fin (n+1))) (d : SpineDart n A B) :
    ((vs.map (station U L)).flatten).count d =
      (vs.map SpineDart.arrival).count d + (vs.map SpineDart.departure).count d +
      ((vs.flatMap U.block).map SpineDart.topSite).count d +
      ((vs.flatMap L.block).map SpineDart.bottomSite).count d := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.flatten_cons,List.flatMap_cons,List.map_append,List.count_append,
      List.count_cons,ih,station,List.map_reverse,List.count_reverse,List.count_nil]
    omega

private theorem center_counts [DecidableEq A] [DecidableEq B] (d : SpineDart n A B)
    (us : List (G×List A)) (ls : List (H×List B)) :
    (us.map topRow).flatten.count d = ((us.flatMap Prod.snd).map SpineDart.topCenter).count d ∧
    (ls.map bottomRow).flatten.count d = ((ls.flatMap Prod.snd).map SpineDart.bottomCenter).count d := by
  constructor
  · induction us with
    | nil => rfl
    | cons s us ih => simp only [List.map_cons,List.flatten_cons,topRow,List.map_reverse,List.count_reverse,
        List.flatMap_cons,List.map_append,List.count_append,ih]
  · induction ls with
    | nil => rfl
    | cons s ls ih => simp only [List.map_cons,List.flatten_cons,bottomRow,List.flatMap_cons,List.map_append,List.count_append,ih]

theorem all_darts [DecidableEq A] [DecidableEq B] (U : PageBlocks G A n) (L : PageBlocks H B n) :
    (map U L).rings.flatten.Perm (catalog (List.finRange (n+1)) U.page.word L.page.word) := by
  apply List.perm_iff_count.mpr
  intro d
  have u := (U.page.star_sites.map (SpineDart.topCenter (n:=n) (B:=B))).count_eq (a:=d)
  have l := (L.page.star_sites.map (SpineDart.bottomCenter (n:=n) (A:=A))).count_eq (a:=d)
  have ctr := center_counts d U.page.stars L.page.stars
  simp only [map,catalog,List.flatten_append,List.count_append,station_counts,ctr.1,ctr.2,U.order,L.order,u,l]

private theorem catalog_unique {vs : List (Fin (n+1))} {as : List A} {bs : List B}
    (v : vs.Nodup) (a : as.Nodup) (b : bs.Nodup) : (catalog vs as bs).Nodup := by
  simp [catalog,List.Nodup,List.pairwise_append,List.pairwise_map,List.forall_mem_append,
    List.forall_mem_map] at v a b ⊢
  (repeat' apply And.intro) <;> first | assumption | (intro x hx d hd e; subst d; simp at hd)

/-- Two pages of disjoint or nested two-arm or four-arm stars, with any number
of ordered sites at each station, give an explicit certified sphere
rotation on the spine edges and one edge per site. -/
theorem sphere [DecidableEq A] [DecidableEq B] (U : PageBlocks G A n) (L : PageBlocks H B n) :
    Sphere (map U L) := by
  have darts := all_darts U L
  refine ⟨darts.symm.nodup (catalog_unique (fin_unique _) U.unique L.unique),?_,
    SpineDart.inverse,SpineDart.proper,?_,sum_nodup (U.page.face_unique U.unique) (L.page.face_unique L.unique),?_,?_,?_⟩
  · intro d
    apply darts.mem_iff.mpr
    cases d <;> simp [catalog,fin_present,U.covered,L.covered]
  · intro xs h
    rcases List.mem_append.mp h with first|bot
    · rcases List.mem_append.mp first with site|top
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp site; exact station_cycle U L v
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp top; exact (centers U L).1 v hv
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp bot; exact (centers U L).2 v hv
  · intro d
    cases d with
    | arrival i => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,L.gap_used _,rfl⟩)
    | departure i => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,U.gap_used _,rfl⟩)
    | topSite a => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,(U.used a).1,rfl⟩)
    | topCenter a => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,(U.used a).2,rfl⟩)
    | bottomSite b => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,(L.used b).2,rfl⟩)
    | bottomCenter b => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,(L.used b).1,rfl⟩)
  · intro f hf
    rcases List.mem_append.mp hf with top|bot
    · obtain ⟨label,hl,rfl⟩ := List.mem_map.mp top
      rcases List.mem_cons.mp hl with rfl|hc
      · exact ⟨.departure (spinePrev 0),by simp [map,face,U.start_gap]⟩
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
        obtain ⟨e,he,w⟩ := U.page.wedge_seen none a ha
        exact ⟨.topCenter e.site,congrArg Sum.inl ((U.page.picked U.unique he).2.trans w)⟩
    · obtain ⟨label,hl,rfl⟩ := List.mem_map.mp bot
      rcases List.mem_cons.mp hl with rfl|hc
      · exact ⟨.arrival 0,by simp [map,face,L.start_gap]⟩
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
        obtain ⟨e,he,w⟩ := L.page.wedge_seen none a ha
        exact ⟨.bottomSite e.site,congrArg Sum.inr ((L.page.picked L.unique he).2.trans w)⟩
  · have u := U.page.census; have l := L.page.census
    rw [darts.length_eq]
    simp [map,bothSides,catalog,Page.faces]
    omega

end Spine
end DiceReduction.Graph.Rotation