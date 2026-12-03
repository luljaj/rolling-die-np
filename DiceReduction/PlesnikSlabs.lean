import DiceReduction.PlesnikRouted
import DiceReduction.GraphPage

namespace DiceReduction.Plesnik.Layout
open Graph.Rotation SlotGraph

/-- One disk in a routing slab services one lane, or the pair of lanes at
the unique transposition. Lanes are recorded in ascending west-side order. -/
inductive Packet (A : Type)
  | one (a : A)
  | pair (a b : A)
deriving DecidableEq, Repr

namespace Packet
def west : Packet A → List A | .one a => [a] | .pair a b => [a,b]
def east (p : Packet A) := p.west.reverse
def op (flip : Bool) (link : A→Coupling V) : Packet A → Patch V
  | .one a => .single (link a)
  | .pair a b => .crossing (link a) (if flip then (link b).swap else link b)
end Packet

def packets : Option Nat → List A → List (Packet A)
  | some 0,a::b::xs => .pair a b :: xs.map .one
  | some (k+1),a::xs => .one a :: packets (some k) xs
  | _,xs => xs.map .one

private theorem singleton_flat (xs : List A) :
    (xs.map Packet.one).flatMap Packet.west=xs ∧ (xs.map Packet.one).flatMap Packet.east=xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih => exact ⟨congrArg (a::·) ih.1,congrArg (a::·) ih.2⟩

theorem packet_banks (k : Option Nat) (xs : List A) :
    (packets k xs).flatMap Packet.west=xs ∧
    (packets k xs).flatMap Packet.east=(k.map (fun i=>swapAt i xs)).getD xs := by
  match k,xs with
  | none,xs => simpa [packets] using singleton_flat xs
  | some 0,[] | some 0,[_] | some (_+1),[] => exact ⟨rfl,rfl⟩
  | some 0,a::b::xs =>
    exact ⟨congrArg (a::b::·) (singleton_flat xs).1,congrArg (b::a::·) (singleton_flat xs).2⟩
  | some (i+1),a::xs =>
    exact ⟨congrArg (a::·) (packet_banks (some i) xs).1,congrArg (a::·) (packet_banks (some i) xs).2⟩

theorem packet_ops (flip : Bool) (join : A→Coupling V) (k : Option Nat) (xs : List A) :
    (packets k xs).map (Packet.op flip join)=slabOps flip join k xs := by
  match k,xs with
  | none,xs | some 0,[] | some 0,[_] | some 0,_::_::_ | some (_+1),[] =>
    simp [packets,slabOps,Packet.op,List.map_map,Function.comp_def]
  | some (i+1),a::xs => exact congrArg (_::·) (packet_ops flip join (some i) xs)

def slabPackets (F : Formula n) (j : Nat) := packets ((schedule F)[j]?) (orderAt F j)

theorem slab_banks (F : Formula n) (j : Nat) :
    (slabPackets F j).flatMap Packet.west=orderAt F j ∧
    (slabPackets F j).flatMap Packet.east=orderAt F (j+1) := by
  obtain ⟨w,e⟩ := packet_banks ((schedule F)[j]?) (orderAt F j)
  refine ⟨w,e.trans ?_⟩
  simp only [orderAt,List.take_succ,route_append]
  cases h : (schedule F)[j]? <;> rfl

/-- Named spoke ends stay distinct even when many end on the same slot. -/
inductive Arm (F : Formula n)
  | slab (j : Fin (columns F)) (o : Occurrence F) (east : Bool)
  | fan (o : Occurrence F) (east : Bool)
  | var (x : Fin n) (positive : Bool)
  | spare (positive : Bool)
deriving DecidableEq

inductive Hub (F : Formula n)
  | slab (j : Fin (columns F)) (lower : Occurrence F)
  | fan (o : Occurrence F)
  | var (x : Fin n)
  | spare
deriving DecidableEq

def Arm.tag {F : Formula n} : Arm F → Tag (Name F)
  | .slab j o false => (spanLink F j o).1
  | .slab j o true => (spanLink F j o).2
  | .fan o false => (fanLink F o).1
  | .fan o true => (fanLink F o).2
  | .var x b => (.variable x b,false)
  | .spare b => (.spare b,false)

/-- Place disks in a page without crossings. The spine first reads the
west bank, then reads the east bank in the opposite direction. -/
def nest (descending : Bool) (g : A→G) (l r : A→S) : List (Packet A) → Page G S
  | [] => .empty
  | .one a :: ps => .two (g a) (l a) (r a) (nest descending g l r ps)
  | .pair a b :: ps =>
    let inner := nest descending g l r ps
    if descending then .four (g a) (l b) (l a) (r b) (r a) inner
    else .four (g a) (l a) (l b) (r a) (r b) inner

private def bank (descending : Bool) (p : Packet A) :=
  if descending then p.east else p.west
private def otherBank (descending : Bool) (p : Packet A) :=
  if descending then p.west else p.east

theorem nest_word (down : Bool) (g : A→G) (l r : A→S) (ps : List (Packet A)) :
    (nest down g l r ps).word =
      (ps.flatMap (bank down)).map l ++ ((ps.flatMap (otherBank down)).reverse.map r) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> cases down <;>
      simp [nest,Page.word,bank,otherBank,Packet.west,Packet.east,List.map_append,ih,List.append_assoc]

def slabPage (F : Formula n) (j : Fin (columns F)) : Page (Hub F) (Arm F) :=
  let down := j.val%2==1
  nest down (.slab j) (fun o=>.slab j o false) (fun o=>.slab j o true)
    (if down then (slabPackets F j.val).reverse else slabPackets F j.val)

private theorem rev_bank (ps : List (Packet A)) (side : Bool) :
    ps.reverse.flatMap (bank side)=(ps.flatMap (otherBank side)).reverse := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> cases side <;>
      simp [List.flatMap_append,bank,otherBank,Packet.west,Packet.east] at ih ⊢ <;> assumption

/-- Both sides of every page follow the actual serpent order. A four-arm
disk replaces the unique crossing, whether the slab runs up or down. -/
theorem slab_page_word (F : Formula n) (j : Fin (columns F)) :
    let w := orderAt F j.val
    let e := orderAt F (j.val+1)
    (slabPage F j).word =
      (if j.val%2=1 then w.reverse else w).map (fun o=>.slab j o false) ++
      (if j.val%2=1 then e else e.reverse).map (fun o=>.slab j o true) := by
  obtain ⟨west,east⟩ := slab_banks F j.val
  dsimp only
  unfold slabPage
  by_cases odd : j.val%2=1
  · simp only [beq_iff_eq.mpr odd,if_true,nest_word,rev_bank]
    have other : (slabPackets F j.val).reverse.flatMap (otherBank true)=
        ((slabPackets F j.val).flatMap Packet.east).reverse := rev_bank _ false
    rw [other]
    change _ = _
    simp only [show otherBank (A:=Occurrence F) true=Packet.west from rfl,west,east,List.reverse_reverse,if_pos odd]
  · have even : (j.val%2==1)=false := beq_eq_false_iff_ne.mpr odd
    simp only [even,if_false,Bool.false_eq_true,nest_word,if_neg odd,
      show bank (A:=Occurrence F) false=Packet.west from rfl,
      show otherBank (A:=Occurrence F) false=Packet.east from rfl,west,east]

end DiceReduction.Plesnik.Layout

