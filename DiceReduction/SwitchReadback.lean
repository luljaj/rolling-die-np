import DiceReduction.SwitchVertical

namespace DiceReduction.Printer
open DiceSwitch Strip Network

set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def verticalCell (y : Nat) (x : Fin 5) : BandCell :=
  (⟨y%20,Nat.mod_lt _ (by decide)⟩,x)

private def skeleton (m : Bool) : List (BandCell × BandCell) :=
  ((List.finRange 4).flatMap fun l => (List.finRange 10).map fun i =>
    (physicalCore (l,i), physicalCore (l,matesFor (gateModes m) l i))) ++
  ((List.finRange 3).flatMap fun l => (List.finRange 5).flatMap fun x =>
    (List.finRange 4).map fun j => (verticalCell (5*l.val+1+j.val) x, verticalCell (5*l.val+2+j.val) x)) ++
  ((List.finRange 5).flatMap fun x =>
    (List.finRange 3).map fun j => (verticalCell (16+j.val) x,verticalCell (17+j.val) x))

private def skeletonOK (m : Bool) : List BandCell → Bool
  | a::b::more => ((skeleton m).contains (a,b) || (skeleton m).contains (b,a)) && skeletonOK m (b::more)
  | _ => true

private theorem skeletonChecked : ∀ (m : Bool) (i : Cell), skeletonOK m (strandCells m i)=true := by decide
private theorem strandLong : ∀ (m : Bool) (i : Cell), 2≤(strandCells m i).length := by decide

private theorem real_core (pre : List Gate) (a : Nat) (v : Node) :
    realSquare (12+spanSum pre) a (physicalCore v)=(site pre a).core v := by
  have positive : ∀ (l : Layer) (i : Cell), 0<coreRow l i := by decide
  apply Prod.ext
  · change 12+spanSum pre+(coreRow v.1 v.2-1)=11+spanSum pre+coreRow v.1 v.2
    have := positive v.1 v.2;omega
  · rfl

private theorem skeleton_used {w} (six : 6≤w) (pre tail : List Gate) (a : Nat) (fit : a+5≤w)
    {vs : List Visit} (r : Route (render w (by omega) (pre++ .switch a::tail)) vs) :
    let m := routeChoice (pre++ .switch a::tail) vs (12+spanSum pre)
    ∀ e∈skeleton m, Uses vs (realSquare (12+spanSum pre) a e.1) (realSquare (12+spanSum pre) a e.2) := by
  intro m e mem
  let h := switch_placement (by omega : 0<w) pre tail a fit
  let ends := switch_endpoints_outside six pre tail a r
  have all := recovered_mates six pre tail a fit r
  change h.mate r ends=matesFor (gateModes m) at all
  rcases List.mem_append.mp mem with either|pad
  · rcases List.mem_append.mp either with core|seam
    · obtain ⟨l,_,hm⟩ := List.mem_flatMap.mp core
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
      have used := h.mate_used r ends l i
      rw [all] at used
      simpa only [real_core] using used
    · obtain ⟨l,_,hm⟩ := List.mem_flatMap.mp seam
      obtain ⟨x,_,hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
      have forced := h.seam_edges r ends l x j
      have eq (k : Fin 5) : seamSquare (site pre a) l x k =
          realSquare (12+spanSum pre) a (verticalCell (5*l.val+1+k.val) x) := by
        apply Prod.ext
        · change 11+spanSum pre+(5*l.val+2+k.val)=12+spanSum pre+((5*l.val+1+k.val)%20)
          omega
        · rfl
      rw [eq,eq] at forced
      simpa [show 5*l.val+1+(j.val+1)=5*l.val+2+j.val by omega] using forced
  · obtain ⟨x,_,hm⟩ := List.mem_flatMap.mp pad
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    have hx : a+x.val<w := by omega
    have y17 := switch_odd_vertical six pre tail a r 17 (by decide) (a+x.val) hx
      (Or.inr (Or.inr (by decide)))
    have y19 := switch_odd_vertical six pre tail a r 19 (by decide) (a+x.val) hx
      (Or.inr (Or.inr (by decide)))
    have cases : ∀ j:Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
    rcases cases j with q|q|q <;> subst j
    · have up := y17.1.symm
      change Uses vs (12+spanSum pre+17-1,_) _ at up
      rwa [show 12+spanSum pre+17-1=12+spanSum pre+16 by omega] at up
    · exact y17.2
    · have up := y19.1.symm
      change Uses vs (12+spanSum pre+19-1,_) _ at up
      rwa [show 12+spanSum pre+19-1=12+spanSum pre+18 by omega] at up

/-- The explicit forward strands selected by inspecting the actual switch
    are also the actual edges of the given board route, including padding,
    all straight lanes, and all three uncontracted spacer rows. -/
theorem switch_section_observed {w} (six : 6≤w) (pre tail : List Gate) (a : Nat) (fit : a+5≤w)
    {vs : List Visit} (r : Route (render w (by omega) (pre++ .switch a::tail)) vs)
    (p : PhysicalPiece) (hp : p∈(switchSection (by omega : 0<w) pre tail a fit
      (routeChoice (pre++ .switch a::tail) vs (12+spanSum pre))).pieces) :
    Consecutive (fun u v : Visit => Uses vs u.square v.square) p.visits ∧ 2≤p.visits.length := by
  let m := routeChoice (pre++ .switch a::tail) vs (12+spanSum pre)
  let start := 12+spanSum pre
  rcases List.mem_append.mp hp with core|out
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp core
    change Consecutive _ (switchPath start a m i) ∧ _
    refine ⟨?_, by simpa [switchPath] using strandLong m i⟩
    let rec lift (cs : List BandCell) (ok : skeletonOK m cs=true) :
        Consecutive (fun u v:Visit => Uses vs u.square v.square) (cs.map (switchVisit start a)) := by
      match cs with
      | [] | [_] => trivial
      | c::z::rest =>
        simp only [skeletonOK,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem] at ok
        refine ⟨?_,lift (z::rest) ok.2⟩
        exact ok.1.elim (fun e => skeleton_used six pre tail a fit r (c,z) e)
          (fun e => (skeleton_used six pre tail a fit r (z,c) e).symm)
    exact lift _ (skeletonChecked m i)
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp out
    have range : x<a ∨ (a+5≤x ∧ x<w) := by
      rcases List.mem_append.mp hx with before|after
      · exact Or.inl (List.mem_range.mp before)
      · have b := List.mem_range'_1.mp after;exact Or.inr ⟨b.1,by omega⟩
    have edge (y z : Fin 20) (eq : y.val+1=z.val) :
        Uses vs (straightVisit start x y).square (straightVisit start x z).square := by
      have forced := inactive_step six pre tail a r x (by omega) (by omega) ⟨y.val,by omega⟩
      change Uses vs (start+y.val,x) (start+z.val,x)
      rw [← eq]
      exact forced
    let rec liftStraight (ys : List (Fin 20)) (ok : Consecutive (fun y z : Fin 20 => y.val+1=z.val) ys) :
        Consecutive (fun u v:Visit => Uses vs u.square v.square) (ys.map (straightVisit start x)) := by
      match ys with
      | [] | [_] => trivial
      | y::z::rest => exact ⟨edge y z ok.1,liftStraight (z::rest) ok.2⟩
    exact ⟨liftStraight _ (by repeat constructor), by change 2≤(straightPath start x).length; simp [straightPath]⟩

end DiceReduction.Printer
