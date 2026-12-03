import DiceReduction.GraphFans

namespace DiceReduction.Graph
open Plane

/-- A face label on either side of each directed source arc. Around a
vertex, read first the incoming fan (right-to-left across each arc), then
the outgoing fan (left-to-right). The equations express equality of
the two labels on every intervening corner in that cyclic order. -/
structure SourceSides {n O B} (small : @Small n O) (F : Fan O) where
  left : Arrow O → B
  right : Arrow O → B
  insideIn : ∀ j e, F.far j = some e → left (F.near j) = right e
  insideOut : ∀ i, O.arity i = 2 → right (startArc small i) = left (endArc small i)
  around : ∀ v : Main n, match inFan v, outFan v with
    | some j, some i => left (F.lastArc j) = left (startArc small i) ∧
                        right (endArc small i) = right (F.near j)
    | some j, none => left (F.lastArc j) = right (F.near j)
    | none, some i => right (endArc small i) = left (startArc small i)
    | none, none => True

namespace SourceSides

def inner {n O B small F} (S : @SourceSides n O B small F) (j : Fin n) : Sum B (Fin n) :=
  if (F.far j).isSome then .inr j else .inl (S.left (F.near j))

def mark {n O B small F} (S : @SourceSides n O B small F) (base : B) : Vertex n → Sum B (Fin n)
  | .proxy j => S.inner j
  | .main v =>
    match inFan v,outFan v with
    | some j,_ => .inl (S.left (F.lastArc j))
    | none,some i => .inl (S.left (startArc small i))
    | none,none => .inl base

def front {n O B small F} (S : @SourceSides n O B small F) (base : B) : Contact O → Sum B (Fin n)
  | .mark v => S.mark base v
  | .root i => .inl (S.right (endArc small i))
  | .finger i w slot =>
    let e := Arrow.mk i w
    if slot then S.inner e.target else .inl (S.left e)

def back {n O B small F} (S : @SourceSides n O B small F) (base : B) : Contact O → Sum B (Fin n)
  | .mark v => S.mark base v
  | .root i => .inl (S.left (startArc small i))
  | .finger i w slot =>
    let e := Arrow.mk i w
    if slot then .inl (S.right e) else S.inner e.target

@[simp] theorem front_false {n O B small F} (S : @SourceSides n O B small F) (base) (e : Arrow O) :
    S.front base (e.finger false) = .inl (S.left e) := rfl
@[simp] theorem back_false {n O B small F} (S : @SourceSides n O B small F) (base) (e : Arrow O) :
    S.back base (e.finger false) = S.inner e.target := rfl
@[simp] theorem front_true {n O B small F} (S : @SourceSides n O B small F) (base) (e : Arrow O) :
    S.front base (e.finger true) = S.inner e.target := rfl
@[simp] theorem back_true {n O B small F} (S : @SourceSides n O B small F) (base) (e : Arrow O) :
    S.back base (e.finger true) = .inl (S.right e) := rfl

@[simp] theorem front_mark {n O B small F} (S : @SourceSides n O B small F) (base) (v) :
    S.front base (.mark v) = S.mark base v := rfl
@[simp] theorem back_mark {n O B small F} (S : @SourceSides n O B small F) (base) (v) :
    S.back base (.mark v) = S.mark base v := rfl
@[simp] theorem front_root {n O B small F} (S : @SourceSides n O B small F) (base) (i) :
    S.front base (.root i) = .inl (S.right (endArc small i)) := rfl
@[simp] theorem back_root {n O B small F} (S : @SourceSides n O B small F) (base) (i) :
    S.back base (.root i) = .inl (S.left (startArc small i)) := rfl

private theorem fixed_end {n O} (small : @Small n O) {i} (one : O.arity i ≠ 2) :
    endArc small i = startArc small i := by
  unfold endArc startArc
  congr 1
  apply Fin.ext
  simp [second,first,one]

theorem tails {n O B small F} (S : @SourceSides n O B small F) (base : B) (i : Fin n) :
    SideCycle (S.front base) (S.back base) (tailRing small i) := by
  by_cases two : O.arity i=2
  · have inside := S.insideOut i two
    simp [tailRing,two,front,back,startArc,endArc] at inside ⊢
    exact inside
  · have coincides := fixed_end small two
    simp [tailRing,two,front,back,startArc,endArc] at coincides ⊢
    rw [coincides]

theorem proxy {n O B small F} (S : @SourceSides n O B small F) (base : B) (j : Fin n) :
    SideCycle (S.back base) (S.front base) (F.ring (.proxy j)) := by
  cases branch : F.far j with
  | none =>
    simp [Fan.ring,Fan.proxyContacts,branch,mark,inner,F.nearTarget]
  | some e =>
    have target := F.farTarget _ _ branch
    have middle := S.insideIn _ _ branch
    simp [Fan.ring,Fan.proxyContacts,branch,mark,inner,F.nearTarget,target,middle]

theorem main {n O B small F} (S : @SourceSides n O B small F) (base : B) (v : Main n) :
    SideCycle (S.back base) (S.front base) (F.ring (.main v)) := by
  have around := S.around v
  cases inc : inFan v with
  | none =>
    cases out : outFan v <;>
      simp [Fan.ring,inc,out,mark] at around ⊢
    exact around
  | some j =>
    cases far : F.far j with
    | none =>
      cases out : outFan v <;>
        simp [Fan.ring,Fan.mainContacts,inc,out,far,mark,inner,F.nearTarget,Fan.lastArc] at around ⊢ <;>
        first | exact around | exact around.symm | exact ⟨around.1.symm,around.2.symm⟩
    | some e =>
      have target := F.farTarget _ _ far
      have middle := S.insideIn _ _ far
      cases out : outFan v <;>
        simp [Fan.ring,Fan.mainContacts,inc,out,far,mark,inner,F.nearTarget,target,Fan.lastArc] at around ⊢ <;>
        first | exact around | exact around.symm | exact ⟨around.1.symm,around.2.symm⟩

theorem shells {n O B small F} (S : @SourceSides n O B small F) (base : B) (v : Vertex n) :
    SideCycle (S.back base) (S.front base) (F.lists.ring v) := by
  cases v with | main a => exact S.main base a | proxy j => exact S.proxy base j

end SourceSides
end DiceReduction.Graph