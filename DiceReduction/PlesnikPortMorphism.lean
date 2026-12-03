import DiceReduction.PlesnikPortGraphs

namespace DiceReduction.Plesnik.PortGraphs
open SlotGraph

/-- A template embedding tracks slots, since two different boundary
sites may belong to the same original vertex. Only named template slots
need have distinct images. At internal vertices both slots are preserved. -/
structure PortMap (X Y : Type) where
  point : X→Y
  bit : X→Bool→Bool
  valid : Tag X→Prop
  trusted : Tag X→Prop
  inject : ∀ p q, valid p → valid q → (point p.1,bit p.1 p.2)=(point q.1,bit q.1 q.2) → p=q

def PortMap.tag (M : PortMap X Y) (t : Tag X) : Tag Y := (M.point t.1,M.bit t.1 t.2)
def PortMap.pair (M : PortMap X Y) (p : Coupling X) : Coupling Y := (M.tag p.1,M.tag p.2)

structure PortMap.Agrees (M : PortMap X Y) (g : SlotGraph X) (h : SlotGraph Y) : Prop where
  dest : ∀ p, M.valid p → h.dest (M.point p.1) (M.bit p.1 p.2) = M.point (g.dest p.1 p.2)
  enabled : ∀ p, M.trusted p → h.enabled (M.point p.1) (M.bit p.1 p.2) = g.enabled p.1 p.2

def extendMap (M : PortMap X Y) (A : Type) : PortMap (X⊕A) (Y⊕A) where
  point := Sum.elim (fun v=>.inl (M.point v)) Sum.inr
  bit := Sum.elim M.bit (fun _ => id)
  valid t := match t.1 with | .inl x => M.valid (x,t.2) | .inr _ => True
  trusted t := match t.1 with | .inl x => M.trusted (x,t.2) | .inr _ => True
  inject := by
    rintro ⟨x,b⟩ ⟨y,c⟩ vx vy eqv
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have e := M.inject (x,b) (y,c) vx vy
          (Prod.ext (Sum.inl.inj (congrArg Prod.fst eqv)) (congrArg (Prod.snd : Tag (Y⊕A)→Bool) eqv))
        exact Prod.ext (congrArg Sum.inl (congrArg Prod.fst e)) (congrArg (Prod.snd : Tag X→Bool) e)
      | inr y => cases (congrArg Prod.fst eqv)
    | inr x =>
      cases y with
      | inl y => cases (congrArg Prod.fst eqv)
      | inr y => exact Prod.ext (congrArg Sum.inr (Sum.inr.inj (congrArg Prod.fst eqv))) (congrArg (Prod.snd : Tag (Y⊕A)→Bool) eqv)

theorem xor_agrees [DecidableEq X] [DecidableEq Y] (M : PortMap X Y) {g h} (ok : M.Agrees g h)
    (a b : Tag X) (av : M.valid a) (bv : M.valid b) :
    (extendMap M (Fin 8)).Agrees (g.xor a b) (h.xor (M.tag a) (M.tag b)) := by
  constructor
  · rintro ⟨v,s⟩ good
    cases v with
    | inl u =>
      change M.valid (u,s) at good
      by_cases hit : (u,s)=a
      · subst a; simp [extendMap,SlotGraph.xor,SlotGraph.encode,PortMap.tag]
      · have miss : (M.point u,M.bit u s) ≠ M.tag a := fun e => hit (M.inject _ _ good av e)
        by_cases other : (u,s)=b
        · subst b; simp only [extendMap,Sum.elim_inl,SlotGraph.xor,SlotGraph.encode,if_neg miss,if_neg hit,PortMap.tag,if_pos rfl]; change (M.point u,M.bit u s) ≠ (M.point a.1,M.bit a.1 a.2) at miss; rw [if_neg miss]; simp
        · have miss₂ : (M.point u,M.bit u s) ≠ M.tag b := fun e => other (M.inject _ _ good bv e)
          simpa only [extendMap,Sum.elim_inl,SlotGraph.xor,SlotGraph.encode,if_neg miss,if_neg hit,
            if_neg other,if_neg miss₂] using congrArg (Sum.inl (β:=Fin 8)) (ok.dest (u,s) good)
    | inr i =>
      have da := ok.dest a av
      have db := ok.dest b bv
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        cases s <;> first | rfl | exact congrArg Sum.inl da | exact congrArg Sum.inl db
  · rintro ⟨v,s⟩ good
    cases v with | inl x => exact ok.enabled (x,s) good | inr i => rfl

theorem relay_agrees (M : PortMap X Y) {g h} (ok : M.Agrees g h)
    (sx : RelaySites X I) (sy : RelaySites Y I)
    (same : ∀ x, sy.site (M.point x)=sx.site x)
    (homes : ∀ i, sy.home i = M.point (sx.home i))
    (clearBit : ∀ i, M.bit (sx.home i) false=false)
    (good : ∀ i, M.valid (sx.home i,false)) :
    (extendMap M (I×Bool)).Agrees (addRelays g sx) (addRelays h sy) := by
  constructor
  · rintro ⟨x,b⟩ okSlot
    cases x with
    | inl x =>
      have dest := ok.dest (x,b) okSlot
      cases visit : sx.site x <;>
        simp [extendMap,addRelays,same,visit,dest] at *
    | inr z =>
      obtain ⟨i,side⟩ := z
      cases side with
      | false => rfl
      | true =>
        have eqv := ok.dest (sx.home i,false) (good i)
        simpa [extendMap,addRelays,homes,clearBit] using congrArg (Sum.inl (β:=I×Bool)) eqv
  · rintro ⟨x,b⟩ okSlot
    cases x with | inl u => exact ok.enabled (u,b) okSlot | inr z => obtain ⟨i,t⟩ := z; cases t <;> rfl

def iterMap (M : PortMap X Y) : (k : Nat) → PortMap (expanded k X) (expanded k Y)
  | 0 => M
  | k+1 => iterMap (extendMap M (Fin 8)) k

theorem wire_agrees [DecidableEq X] [DecidableEq Y] (M : PortMap X Y) {g h} (ok : M.Agrees g h)
    (k : Nat) (xs : Fin k→Coupling X)
    (valid : ∀ j, M.valid (xs j).1 ∧ M.valid (xs j).2) :
    (iterMap M k).Agrees (wireAll g k xs) (wireAll h k (fun j=>M.pair (xs j))) := by
  match k with
  | 0 => exact ok
  | k+1 =>
    let m := extendMap M (Fin 8)
    let rest := fun i : Fin k => liftPair (xs i.succ)
    have localOk := xor_agrees M ok (xs 0).1 (xs 0).2 (valid 0).1 (valid 0).2
    exact wire_agrees m localOk k rest (fun j => valid j.succ)

def crossMap (M : PortMap X Y) : PortMap (expanded 5 (Core X)) (expanded 5 (Core Y)) :=
  iterMap (extendMap (extendMap M (Fin 8)) (Fin 4×Bool)) 5

theorem crossed_agrees [DecidableEq X] [DecidableEq Y] (M : PortMap X Y) {g h} (ok : M.Agrees g h)
    (vert hor : Coupling X)
    (v : M.valid vert.1 ∧ M.valid vert.2) (a : M.valid hor.1 ∧ M.valid hor.2) :
    (crossMap M).Agrees (crossed g vert hor) (crossed h (M.pair vert) (M.pair hor)) := by
  let m := extendMap M (Fin 8)
  let m' := extendMap m (Fin 4×Bool)
  have localOk := xor_agrees M ok vert.1 vert.2 v.1 v.2
  have relay := relay_agrees m localOk (rungSites X) (rungSites Y)
    (by rintro (z|i) <;> rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => trivial)
  have ext := wire_agrees m' relay 5 (mini hor) (by
    intro i
    match i with
    | 0 => exact ⟨a.1,trivial⟩
    | 1 | 2 | 3 => exact ⟨trivial,trivial⟩
    | 4 => exact ⟨trivial,a.2⟩)
  have comm (i : Fin 5) : m'.pair (mini hor i) = mini (M.pair hor) i := by
    match i with | 0 | 1 | 2 | 3 | 4 => rfl
  simpa only [crossMap,crossed,comm] using ext

end DiceReduction.Plesnik.PortGraphs