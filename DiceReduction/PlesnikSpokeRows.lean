import DiceReduction.PlesnikContract

namespace DiceReduction.Graph.Rotation

/-- The three kinds of vertex encountered after placing station disks. -/
inductive SpokeRow (D P : Type)
  | body (ds : List D)
  | center (ids : List P)
  | tip (id : P) (first last : D)

namespace SpokeRow

def render : SpokeRow D P → List (D ⊕ (P×Bool))
  | .body ds => ds.map Sum.inl
  | .center ids => Spokes.starRow ids
  | .tip i d e => [.inr (i,true),.inl d,.inl e]

def body? : SpokeRow D P → Option (List D) | .body ds => some ds | _ => none
def center? : SpokeRow D P → Option (List P) | .center ids => some ids | _ => none
def tip? : SpokeRow D P → Option (P×(D×D)) | .tip i d e => some (i,(d,e)) | _ => none

private def select (b : Bool) : D ⊕ (P×Bool) → Option P
  | .inl _ => none | .inr (p,s) => if s=b then some p else none

private theorem select_rows (rs : List (SpokeRow D P)) :
    (rs.map render).flatten.filterMap (select false)=(rs.filterMap center?).flatten ∧
    (rs.map render).flatten.filterMap (select true)=(rs.filterMap tip?).map Prod.fst := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    rcases r with ds|ids|⟨i,d,e⟩ <;>
      simp [render,select,center?,tip?,Spokes.starRow,List.filterMap_append,List.filterMap_map,Function.comp_def,ih.1,ih.2]

private theorem selected_unique {ds : List (D ⊕ (P×Bool))} (nd : ds.Nodup) (b) :
    (ds.filterMap (select b)).Nodup := by
  apply nd.filterMap (select b)
  intro a c ne x hx y hy eq
  subst y
  rcases a with a|⟨i,s⟩ <;> rcases c with c|⟨j,t⟩ <;> simp [select] at hx hy
  by_cases sb : s=b <;> by_cases tb : t=b <;> simp_all

private theorem selected_all {ds : List (D ⊕ (P×Bool))} (all : ∀ d,d∈ds) (b) :
    ∀ p,p∈ds.filterMap (select b) := by
  intro p
  exact List.mem_filterMap.mpr ⟨.inr (p,b),all _,by simp [select]⟩

private theorem together {A : Type} [DecidableEq A] {xs ys : List A}
    (x : xs.Nodup) (y : ys.Nodup) (mem : ∀ a,a∈xs ↔ a∈ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  have count (zs : List A) (nd : zs.Nodup) (a : A) : zs.count a=if a∈zs then 1 else 0 := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
      obtain ⟨fresh,ok⟩ := List.nodup_cons.mp nd
      by_cases e : z=a
      · subst z; simp [List.count_cons,List.count_eq_zero.mpr fresh]
      · simp [List.count_cons,e,Ne.symm e,ih ok]
  intro a
  simp only [count xs x,count ys y,mem]

def lookup [DecidableEq P] (rs : List (SpokeRow D P)) (i : P) : Option (D×D) :=
  ((rs.filterMap tip?).find? (fun entry=>decide (entry.1=i))).map Prod.snd

private theorem lookup_present [DecidableEq P] {rs : List (SpokeRow D P)}
    (nd : ((rs.filterMap tip?).map Prod.fst).Nodup) {i x y} (stored : (i,x,y)∈rs.filterMap tip?) :
    lookup rs i=some (x,y) := by
  let table := rs.filterMap tip?
  have find (xs : List (P×(D×D))) (nd : (xs.map Prod.fst).Nodup) (h : (i,x,y)∈xs) :
      (xs.find? (fun e => decide (e.1=i))).map Prod.snd=some (x,y) := by
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      rcases List.mem_cons.mp h with rfl|rest
      · simp
      · have ne : a.1≠i := fun eq=>fresh (eq ▸ List.mem_map.mpr ⟨_,rest,rfl⟩)
        simp [ne,ih tail rest]
  exact find table nd stored

private theorem split_rows (rs : List (SpokeRow D P)) :
    rs.Perm (((rs.filterMap body?).map .body ++ (rs.filterMap center?).map .center) ++
      (rs.filterMap tip?).map (fun (i,a,b) => .tip i a b)) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    rcases r with ds|ids|⟨i,a,b⟩
    · simpa [body?,center?,tip?] using ih.cons (.body ds)
    · apply (ih.cons (.center ids)).trans
      simp only [body?,center?,tip?,List.filterMap_cons_none,List.filterMap_cons_some,List.map_cons,
        List.append_assoc,List.cons_append]
      exact List.perm_middle.symm
    · apply (ih.cons (.tip i a b)).trans
      simp only [body?,center?,tip?,List.filterMap_cons_none,List.filterMap_cons_some,List.map_cons]
      exact List.perm_middle.symm

/-- Recover every surviving stub and its opposite from the actual sphere
rotation. Trivalence is the sole local premise on the contracted sites. -/
def recoverData [DecidableEq P] (R : Map (D⊕(P×Bool)) F) (rs : List (SpokeRow D P))
    (rows : R.rings.Perm (rs.map render)) (s : Sphere R) (mate : D→D)
    (ordinary : ∀ d,R.mate (.inl d)=.inl (mate d))
    (spoke : ∀ i b,R.mate (.inr (i,b))=.inr (i,!b)) :
    {p : Spokes D P // p.other=rs.filterMap body? ∧ p.centers=rs.filterMap center? ∧
      p.mate=mate ∧ (∀ i x y, .tip i x y∈rs → p.first i=x ∧ p.last i=y) ∧
      p.Fits R ∧ Sphere (p.core R)} := by
  have nd := rows.flatten.nodup s.distinct
  have all := fun d=>rows.flatten.mem_iff.mp (s.complete d)
  obtain ⟨cent,tip⟩ := select_rows rs
  have ns := tip ▸ selected_unique nd true
  have nc := cent ▸ selected_unique nd false
  have cs := cent ▸ selected_all all false
  have ts := tip ▸ selected_all all true
  let entries := rs.filterMap tip?
  have defined (i : P) : (lookup rs i).isSome := by
    obtain ⟨⟨_,x,y⟩,stored,rfl⟩ := List.mem_map.mp (ts i)
    simp [lookup_present ns stored]
  let value := fun i=>(lookup rs i).get (defined i)
  let p : Spokes D P := ⟨rs.filterMap body?,rs.filterMap center?,entries.map Prod.fst,
    fun i=>(value i).1,fun i=>(value i).2,mate⟩
  have got (i : P) (x y : D) (h : (i,x,y)∈entries) : value i=(x,y) :=
    Option.some.inj ((Option.some_get (defined i)).trans (lookup_present ns h))
  have names : entries.map (fun (i,x,y)=>render (.tip i x y)) =
      (entries.map Prod.fst).map p.siteRow := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨i,x,y⟩ h
    simp [p,Spokes.siteRow,render,Function.comp_def,got i x y h]
  have fits : p.Fits R := by
    refine ⟨rows.trans ((split_rows rs).map render |>.trans ?_),ordinary,spoke,ts,
      together nc ns (fun a=>⟨fun _=>ts a,fun _=>cs a⟩)⟩
    simp only [List.map_append,List.map_map,Function.comp_def]
    apply List.Perm.of_eq
    change _ ++ entries.map (fun (i,x,y)=>render (.tip i x y)) = _
    rw [names];rfl
  refine ⟨p,rfl,rfl,rfl,?_,fits,p.sphere R fits s⟩
  intro i x y h
  have found := got i x y (List.mem_filterMap.mpr ⟨_,h,rfl⟩)
  exact ⟨congrArg Prod.fst found,congrArg Prod.snd found⟩

theorem recover [DecidableEq P] (R : Map (D⊕(P×Bool)) F) (rs : List (SpokeRow D P))
    (rows : R.rings.Perm (rs.map render)) (s : Sphere R) (mate : D→D)
    (ordinary : ∀ d,R.mate (.inl d)=.inl (mate d))
    (spoke : ∀ i b,R.mate (.inr (i,b))=.inr (i,!b)) :
    ∃ p : Spokes D P, p.other=rs.filterMap body? ∧ p.centers=rs.filterMap center? ∧
      p.mate=mate ∧ (∀ i x y, .tip i x y∈rs → p.first i=x ∧ p.last i=y) ∧
      p.Fits R ∧ Sphere (p.core R) := by
  let p := recoverData R rs rows s mate ordinary spoke
  exact ⟨p.val,p.property⟩

end SpokeRow
end DiceReduction.Graph.Rotation
