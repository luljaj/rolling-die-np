import DiceReduction.PlesnikTipShape
import DiceReduction.PlesnikSpokeRows

namespace DiceReduction.Graph.Rotation

def renameDarts (R : Map A F) (encode : A→B) (decode : B→A) : Map B F where
  rings := R.rings.map (List.map encode)
  mate d := encode (R.mate (decode d))
  face d := R.face (decode d)
  faces := R.faces

theorem rename_sphere (R : Map A F) (s : Sphere R) (encode : A→B) (decode : B→A)
    (left : ∀ a,decode (encode a)=a) (right : ∀ b,encode (decode b)=b) :
    Sphere (renameDarts R encode decode) := by
  let M := renameDarts R encode decode
  refine ⟨?_,?_,?_,?_,?_,s.unique,fun b=>s.listed _,?_,?_⟩
  · simp only [renameDarts,mapped_flatten]
    exact s.distinct.map _ (fun _ _ diff same=>diff (by simpa only [left] using congrArg decode same))
  · intro b; simp only [renameDarts,mapped_flatten]
    exact List.mem_map.mpr ⟨_,s.complete _,right b⟩
  · intro b; simp [renameDarts,left,s.inverse,right]
  · intro b eq
    exact s.proper (decode b) (by simpa [renameDarts,left] using congrArg decode eq)
  · intro row hr
    obtain ⟨xs,mem,rfl⟩ := List.mem_map.mp hr
    exact map_cycle id encode (s.cycles xs mem) (fun x _=>by simp [renameDarts,left])
      (fun x _=>by simp [renameDarts,left])
  · intro f hf
    obtain ⟨a,eq⟩ := s.attained f hf
    exact ⟨encode a,by simp [renameDarts,left,eq]⟩
  · simp only [renameDarts,mapped_flatten,List.length_map]; exact s.euler

end DiceReduction.Graph.Rotation

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation

abbrev ArmId (F : Formula n) := SiteOn F true ⊕ SiteOn F false
abbrev SlotSegment (F : Formula n) := Σ i,(railInternal F i).J
abbrev RealDart (F : Formula n) := (RailIndex F × Bool) ⊕ SlotSegment F
abbrev Overlay (F : Formula n) := RealDart F ⊕ (ArmId F × Bool)

def labelOld {F : Formula n} : FormulaDart F → Overlay F
  | .arrival i => .inl (.inl (i,false)) | .departure i => .inl (.inl (i,true))
  | .topSite a => .inr (.inl a,true) | .topCenter a => .inr (.inl a,false)
  | .bottomSite b => .inr (.inr b,true) | .bottomCenter b => .inr (.inr b,false)
def labelOverlay {F : Formula n} : FormulaDart F ⊕ SlotSegment F → Overlay F
  | .inl d => labelOld d | .inr s => .inl (.inr s)
def unlabel {F : Formula n} : Overlay F → FormulaDart F ⊕ SlotSegment F
  | .inl (.inl (i,false)) => .inl (.arrival i) | .inl (.inl (i,true)) => .inl (.departure i)
  | .inl (.inr s) => .inr s
  | .inr (.inl a,true) => .inl (.topSite a) | .inr (.inl a,false) => .inl (.topCenter a)
  | .inr (.inr a,true) => .inl (.bottomSite a) | .inr (.inr a,false) => .inl (.bottomCenter a)

def overlayMap (F : Formula n) := renameDarts (splitMap F) labelOverlay unlabel

theorem overlay_sphere (F : Formula n) : Sphere (overlayMap F) := by
  apply rename_sphere _ (split_sphere F)
  · rintro (old|seg);cases old <;> rfl; rfl
  · rintro ((⟨i,b⟩|seg)|⟨(a|a),b⟩) <;> first | rfl | cases b <;> rfl

def realMate {F : Formula n} : RealDart F → RealDart F
  | .inl (i,false) => .inl (spinePrev i,true) | .inl (i,true) => .inl (spineNext i,false)
  | .inr ⟨i,j⟩ => .inr ⟨i,(railInternal F i).patch.mate j⟩

theorem overlay_ordinary (F : Formula n) (d : RealDart F) :
    (overlayMap F).mate (.inl d)=.inl (realMate d) := by
  rcases d with ⟨i,b⟩|⟨i,j⟩ <;> first | rfl | cases b <;> rfl

theorem overlay_spoke (F : Formula n) (a : ArmId F) (b : Bool) :
    (overlayMap F).mate (.inr (a,b))=.inr (a,!b) := by cases a <;> cases b <;> rfl

/-- The cyclic order at every center of the map, using the two-page
construction's actual oriented arm list. -/
def hubRows (F : Formula n) : List (List (ArmId F)) :=
  (formulaPage F true).page.stars.map (fun z=>z.2.reverse.map Sum.inl) ++
  (formulaPage F false).page.stars.map (fun z=>z.2.map Sum.inr)

theorem mapped_centers (F : Formula n) :
    ((centers F).map (List.map (fun d=>labelOld d))) =
      (hubRows F).map (Spokes.starRow (D:=RealDart F)) := by
  simp [centers,hubRows,List.map_append,List.map_map,Spokes.starRow,Spine.topRow,Spine.bottomRow,
    Function.comp_def,labelOld]

end DiceReduction.Plesnik.Layout

