import DiceReduction.PlesnikSlabs
import DiceReduction.GraphSpine

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation

def pages (build : X→Page G A) : List X → Page G A
  | [] => .empty
  | a::xs => .append (build a) (pages build xs)

theorem pages_word (build : X→Page G A) (xs : List X) :
    (pages build xs).word = xs.flatMap (fun a => (build a).word) := by
  induction xs <;> simp [pages,Page.word, *]

def active {F : Formula n} (top : Bool) (j : Fin (columns F)) : Bool := ((j.val%2==0)==top)

def layer {F : Formula n} (top : Bool) (j : Fin (columns F)) : Page (Hub F) (Arm F) :=
  if active top j then slabPage F j else .empty

def westOrder (F : Formula n) (j : Fin (columns F)) :=
  if j.val%2=1 then (orderAt F j.val).reverse else orderAt F j.val

def westWord {F : Formula n} (top : Bool) (j : Fin (columns F)) :=
  if active top j then (westOrder F j).map (fun o => Arm.slab j o false) else []

def eastWord {F : Formula n} (top : Bool) (j : Fin (columns F)) :=
  if active top j then (serpent F j).map (fun o => Arm.slab j o true) else []

theorem layer_word {F : Formula n} (top : Bool) (j : Fin (columns F)) :
    (layer top j).word = westWord top j ++ eastWord top j := by
  by_cases a : active top j=true
  · by_cases odd : j.val%2=1
    · have even : j.val%2≠0 := by omega
      simp [layer,westWord,eastWord,westOrder,a,slab_page_word,odd,serpent,even]
    · have even : j.val%2=0 := by omega
      simp [layer,westWord,eastWord,westOrder,a,slab_page_word,odd,serpent,even]
  · simp [layer,westWord,eastWord,a,Page.word]

def fanPage (F : Formula n) : Page (Hub F) (Arm F) :=
  nest false Hub.fan (fun o => .fan o false) (fun o => .fan o true) ((grouped F).reverse.map Packet.one)

theorem fan_word (F : Formula n) :
    (fanPage F).word = (grouped F).reverse.map (fun o=>.fan o false) ++ (grouped F).map (fun o=>.fan o true) := by
  have flat (xs : List (Occurrence F)) : (xs.map Packet.one).flatMap Packet.west=xs ∧
      (xs.map Packet.one).flatMap Packet.east=xs := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih => exact ⟨congrArg (x::·) ih.1,congrArg (x::·) ih.2⟩
  rw [fanPage,nest_word]
  change (((grouped F).reverse.map Packet.one).flatMap Packet.west).map _ ++
      (((grouped F).reverse.map Packet.one).flatMap Packet.east).reverse.map _ = _
  rw [(flat (grouped F).reverse).1,(flat (grouped F).reverse).2,List.reverse_reverse]

def varPage (F : Formula n) (x : Fin n) : Page (Hub F) (Arm F) :=
  .two (.var x) (.var x true) (.var x false) .empty
def sparePage (F : Formula n) : Page (Hub F) (Arm F) :=
  .two .spare (.spare true) (.spare false) .empty

def tailPage (F : Formula n) (top : Bool) : Page (Hub F) (Arm F) :=
  if top then .append (pages (varPage F) (List.finRange n)) (sparePage F) else fanPage F

def railPage (F : Formula n) (top : Bool) : Page (Hub F) (Arm F) :=
  .append (pages (layer top) (List.finRange (columns F))) (tailPage F top)

theorem occ_unique (F : Formula n) : (occurrences F).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => (fin_unique _).map _ (fun _ _ ne eqv => ne (congrArg Prod.snd eqv)),
    (fin_unique _).imp ?_⟩
  intro i j ne x hx y hy e
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact ne (congrArg Prod.fst e)

theorem west_unique (F : Formula n) (j) : (westOrder F j).Nodup := by
  have ok := (route_perm ((schedule F).take j.val) (occurrences F)).symm.nodup (occ_unique F)
  unfold westOrder; split <;> first | exact ok | exact (List.reverse_perm _).symm.nodup ok

theorem east_unique (F : Formula n) (j) : (serpent F j).Nodup := by
  have ok := (route_perm ((schedule F).take (j.val+1)) (occurrences F)).symm.nodup (occ_unique F)
  unfold serpent; split <;> first | exact ok | exact (List.reverse_perm _).symm.nodup ok

private theorem slab_unique (j : Fin (columns F)) (top) : (layer top j).word.Nodup := by
  rw [layer_word]
  by_cases a : active top j=true
  · simp only [westWord,eastWord,if_pos a]
    apply List.pairwise_append.mpr
    refine ⟨(west_unique F j).map _ (by intro x y ne h; cases h; exact ne rfl),
      (east_unique F j).map _ (by intro x y ne h; cases h; exact ne rfl),?_⟩
    intro x hx y hy e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    cases e
  · simp [westWord,eastWord,a]

private theorem arm_of_layer (j : Fin (columns F)) (top) (a : Arm F) (h : a∈(layer top j).word) :
    ∃ o b, a=.slab j o b := by
  rw [layer_word] at h
  by_cases yes : active top j=true
  · simp only [westWord,eastWord,if_pos yes,List.mem_append,List.mem_map] at h
    rcases h with ⟨o,_,rfl⟩|⟨o,_,rfl⟩ <;> exact ⟨_,_,rfl⟩
  · simp [westWord,eastWord,yes] at h

theorem slabs_unique (F : Formula n) (top) :
    (pages (layer top) (List.finRange (columns F))).word.Nodup := by
  rw [pages_word]
  apply List.pairwise_flatMap.mpr
  refine ⟨fun j _ => slab_unique j top,(fin_unique _).imp ?_⟩
  intro i j ne x hx y hy e
  obtain ⟨_,_,rfl⟩ := arm_of_layer i top _ hx
  obtain ⟨_,_,rfl⟩ := arm_of_layer j top _ hy
  cases e; exact ne rfl

private theorem tail_unique (F : Formula n) (top) : (tailPage F top).word.Nodup := by
  cases top with
  | false =>
    have groups := (grouped_perm F).symm.nodup (occ_unique F)
    change (fanPage F).word.Nodup
    rw [fan_word]; apply List.pairwise_append.mpr
    refine ⟨((List.reverse_perm _).symm.nodup groups).map _ (by intro x y ne h; cases h; exact ne rfl),
      groups.map _ (by intro x y ne h; cases h; exact ne rfl),?_⟩
    intro x hx y hy e; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy; cases e
  | true =>
    simp only [tailPage,if_true,Page.word,pages_word,varPage,sparePage,List.append_nil,List.cons_append,List.nil_append]
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_flatMap.mpr ⟨?_,(fin_unique _).imp ?_⟩,by simp [List.nodup_cons],?_⟩
    · intro i hi; simp [List.nodup_cons]
    · intro i j ne a ha b hb e
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all
    · intro a ha b hb e; obtain ⟨x,_,mem⟩ := List.mem_flatMap.mp ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem hb
      rcases mem with rfl|rfl <;> rcases hb with rfl|rfl <;> cases e

theorem rail_page_unique (F : Formula n) (top) : (railPage F top).word.Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨slabs_unique F top,tail_unique F top,?_⟩
  intro a ha b hb e
  rw [pages_word] at ha
  obtain ⟨j,_,inRow⟩ := List.mem_flatMap.mp ha
  obtain ⟨o,side,rfl⟩ := arm_of_layer j top _ inRow
  subst b
  cases top with
  | false => simp [tailPage,fan_word] at hb
  | true => simp [tailPage,Page.word,pages_word,varPage,sparePage] at hb

end DiceReduction.Plesnik.Layout