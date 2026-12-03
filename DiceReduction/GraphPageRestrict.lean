import DiceReduction.GraphPageBlocks

namespace DiceReduction.Graph.Rotation
open DiceReduction.Graph

namespace Page

/-- Restrict the site type to the sites actually used by a page. The
hub labels and every boundary/center order stay explicit. -/
def restrict (p : Page G A) (keep : A→Prop) (all : ∀ a∈p.word,keep a) : Page G (Subtype keep) :=
  match p with
  | .empty => .empty
  | .append x y =>
    .append (x.restrict keep (fun a h=>all a (List.mem_append_left _ h)))
      (y.restrict keep (fun a h=>all a (List.mem_append_right _ h)))
  | .two g a b x =>
    .two g ⟨a,all _ (by simp [word])⟩ ⟨b,all _ (by simp [word])⟩
      (x.restrict keep (fun a h=>all a (by simp [word,h])))
  | .four g a b c d x =>
    .four g ⟨a,all _ (by simp [word])⟩ ⟨b,all _ (by simp [word])⟩
      ⟨c,all _ (by simp [word])⟩ ⟨d,all _ (by simp [word])⟩
      (x.restrict keep (fun a h=>all a (by simp [word,h])))

theorem restrict_word (p : Page G A) (keep : A→Prop) (all) :
    ((p.restrict keep all).word.map Subtype.val)=p.word := by
  induction p <;> simp [restrict,word, *]

theorem restrict_stars (p : Page G A) (keep : A→Prop) (all) :
    (p.restrict keep all).stars.map (fun s => (s.1,s.2.map Subtype.val)) = p.stars := by
  induction p <;> simp only [restrict,stars,List.map_nil,List.map_cons,List.map_append, *]

end Page

private theorem map_val_eq {A : Type} {keep : A→Prop} {xs ys : List (Subtype keep)}
    (h : xs.map Subtype.val = ys.map Subtype.val) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨v,t⟩ := List.cons.inj h
      rw [Subtype.ext v,ih t]

def restrictBlocks {G A n} (p : Page G A) (row : Fin (n+1)→List A)
    (seq : (List.finRange (n+1)).flatMap row=p.word) (unique : p.word.Nodup) :
    PageBlocks G {a // a∈p.word} n :=
  let keep := fun a => a∈p.word
  let localRow := fun i => (row i).pmap (fun a (h:keep a) => ⟨a,h⟩)
    (fun a h => show a∈p.word from seq ▸ List.mem_flatMap.mpr ⟨i,fin_present i,h⟩)
  let page := p.restrict keep (fun _ h=>h)
  have word : page.word.map Subtype.val=p.word := p.restrict_word .. 
  have rowVal (i) : (localRow i).map Subtype.val=row i := by simp [localRow,List.map_pmap]
  ⟨page,localRow,by
    apply map_val_eq
    rw [word,List.map_flatMap]; simpa only [rowVal] using seq,
    by
      have nd := word ▸ unique
      exact nd.of_map Subtype.val (fun _ _ ne e => ne (congrArg Subtype.val e)),
    by
      intro site
      have found : site.val∈page.word.map Subtype.val := by rw [word]; exact site.property
      obtain ⟨b,hb,id⟩ := List.mem_map.mp found
      have equ : b=site := Subtype.ext id
      exact equ ▸ hb⟩

end DiceReduction.Graph.Rotation