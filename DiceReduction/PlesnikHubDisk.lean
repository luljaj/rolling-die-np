import DiceReduction.PlesnikContractMap
import DiceReduction.PlesnikMirror
import DiceReduction.PlesnikPatchFaces

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation PortGraphs

instance {F : Formula n} (i : RailIndex F) : DecidableEq (railInternal F i).J := (railInternal F i).decJ
instance {F : Formula n} (i : RailIndex F) : DecidableEq (railInternal F i).K := (railInternal F i).decK
def sigmaEq {A : Type} {B : A→Type} [DecidableEq A] [∀ i,DecidableEq (B i)] : DecidableEq (Sigma B) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  if eq : i=j then
    subst j
    if same : x=y then exact isTrue (by cases same; rfl)
    else exact isFalse (fun h=>same (eq_of_heq (Sigma.mk.inj h).2))
  else exact isFalse (fun h=>eq (congrArg Sigma.fst h))
instance (F : Formula n) : DecidableEq (SlotSegment F) := sigmaEq
instance (F : Formula n) : DecidableEq (RealDart F) := by unfold RealDart; infer_instance

/-- Place a reflected disk on an actual port row. The reversed indexing
makes the edge endpoints agree with the unreflected disk template. -/
def bindMirror [DecidableEq D] [DecidableEq J] [DecidableEq K] (xs : List D) (nd : xs.Nodup)
    (size : xs.length=k+1) (P : Patch (Fin (k+1)) J K) (h : Fills P (List.finRange (k+1)))
    (back : ∀ i,P.back (.inl i)=.inl (spineNext i)) : NamedDisk D xs := by
  let ys := xs.reverse
  have len : ys.length=k+1 := by simpa [ys] using size
  let name := fun i : Fin (k+1) => ys[i.val]'(by rw [len];exact i.isLt)
  have idx : (List.finRange (k+1)).map name=ys := by
    apply List.ext_getElem
    · simp [len]
    · intro j h g; simp [name]
  have inj (i j) (e : name i=name j) : i=j := by
    let orig := (List.reverse_perm _).symm.nodup nd
    apply Fin.ext
    by_cases same:i.val=j.val
    · exact same
    · have order : i.val<j.val ∨ j.val<i.val := by omega
      rcases order with u|v
      · exact False.elim (List.pairwise_iff_getElem.mp orig i.val j.val (by rw [len];exact i.isLt) (by rw [len];exact j.isLt) u e)
      · exact False.elim (List.pairwise_iff_getElem.mp orig j.val i.val (by rw [len];exact j.isLt) (by rw [len];exact i.isLt) v e.symm)
  let order := (List.finRange (k+1)).reverse
  have valid := rename_fills P.mirror (h.mirror P back) name (findPort order name)
    (fun _ hi=>find_port _ _ (fun a _ b _=>inj a b) hi)
  have bind : order.map name=xs := by simp [order,idx,ys]
  exact ⟨_,_,_,bind ▸ valid,inferInstance,inferInstance⟩

def bindBottomCross [DecidableEq D] (xs : List D) (nd : xs.Nodup) (size : xs.length=8) :
    NamedDisk D xs := by
  let a := xs.take 2
  let b := xs.drop 2
  have orig : a++b=xs := List.take_append_drop .. 
  have perm : (b++a).Perm xs := orig ▸ List.perm_append_comm
  let piece := bindPorts (b++a) (perm.symm.nodup nd) (perm.length_eq.trans size) crossDisk.patch cross_disk_fills
  exact ⟨piece.J,piece.K,piece.patch,orig ▸ piece.valid.rotate _,piece.decJ,piece.decK⟩

private theorem two_four {G A : Type} (w : Page G A) {s} (mem : s∈w.stars) :
    s.2.length=2 ∨ s.2.length=4 := by
  induction w with
  | empty => contradiction
  | append l r il ir => rcases List.mem_append.mp mem with h|h;exact il h;exact ir h
  | two g a b p ih => rcases List.mem_cons.mp mem with rfl|h; exact Or.inl rfl; exact ih h
  | four g a b c d p ih => rcases List.mem_cons.mp mem with rfl|h; exact Or.inr rfl; exact ih h

theorem hub_lengths (F : Formula n) {xs : List (ArmId F)} (h : xs∈hubRows F) :
    xs.length=2 ∨ xs.length=4 := by
  rcases List.mem_append.mp h with up|low
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp up;simpa using two_four _ hz
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp low;simpa using two_four _ hz

def topArm {F : Formula n} : ArmId F→Bool | .inl _=>true | .inr _=>false

set_option maxHeartbeats 250000 in
/-- Every top center is placed in a mirror image. In a lower crossing
the first site of the coarse boundary belongs to the across-pair; the
two-stub rotation starts the numbered template at the vertical-pair. -/
def installHub (F : Formula n) (p : Spokes (RealDart F) (ArmId F)) (i : Fin ((hubRows F).length))
    (nd : (p.doubled ((hubRows F).get i)).Nodup) : NamedDisk (RealDart F) (p.doubled ((hubRows F).get i)) := by
  let arms := (hubRows F).get i
  let xs := p.doubled arms
  have len : xs.length=2*arms.length := by
    simp [xs,Spokes.doubled,List.length_flatMap,List.map_const',Nat.mul_comm]
  have options := hub_lengths F (List.getElem_mem (l:=hubRows F) (n:=i.val) i.isLt)
  if four : arms.length=4 then
    have k : xs.length=8 := by omega
    if (arms.head?.map (topArm (F:=F))).getD false then
      exact bindMirror (k:=7) xs nd k crossDisk.patch cross_disk_fills (by decide)
    else exact bindBottomCross xs nd k
  else
    have k : xs.length=4 := by change arms.length=2 ∨ arms.length=4 at options;omega
    if (arms.head?.map (topArm (F:=F))).getD false then
      exact bindMirror (k:=3) xs nd k singleDisk.patch single_disk_fills (by decide)
    else exact bindPorts xs nd k singleDisk.patch single_disk_fills

end DiceReduction.Plesnik.Layout

