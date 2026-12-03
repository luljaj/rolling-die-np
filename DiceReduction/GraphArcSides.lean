import DiceReduction.GraphCutFans

namespace DiceReduction.Graph

structure ArcSides {n} (I : Incidence n) (B : Type) where
  left : Fin n → Fin n → B
  right : Fin n → Fin n → B
  inPair : ∀ j k, (I.incoming j).extra = some k → left (I.incoming j).first j = right k j
  outPair : ∀ i k, (I.outgoing i).extra = some k → right i (I.outgoing i).first = left i k

def ArcSides.beforeOut {n I B} (S : @ArcSides n I B) (i) := S.left i (I.outgoing i).first
def ArcSides.afterOut {n I B} (S : @ArcSides n I B) (i) := S.right i (I.outgoing i).last
def ArcSides.beforeIn {n I B} (S : @ArcSides n I B) (j) := S.right (I.incoming j).first j
def ArcSides.afterIn {n I B} (S : @ArcSides n I B) (j) := S.left (I.incoming j).last j

def CutCorners {n I B} (S : @ArcSides n I B) :=
  ∀ v : Main n, match inFan v,outFan v with
    | some j,some i => S.afterIn j=S.beforeOut i ∧ S.afterOut i=S.beforeIn j
    | some j,none => S.afterIn j=S.beforeIn j
    | none,some i => S.afterOut i=S.beforeOut i
    | none,none => True

def ClosedCorners {n I B} (S : @ArcSides n I B) :=
  ∀ i, S.afterIn i=S.beforeOut i ∧ S.afterOut i=S.beforeIn i

namespace Incidence

@[simp] theorem first_target {n} (I : Incidence n) (i) :
    (startArc I.small i).target = (I.outgoing i).first := rfl

@[simp] theorem last_target {n} (I : Incidence n) (i) :
    (endArc I.small i).target = (I.outgoing i).last := by
  change (I.outgoing i).nth (if (I.outgoing i).size=2 then 1 else 0) = _
  cases h : (I.outgoing i).extra <;> simp [Ports.nth,Ports.last,Ports.size,h]

@[simp] theorem near_tail {n} (I : Incidence n) (j) :
    (I.fan.near j).tail = (I.incoming j).first := rfl

@[simp] theorem last_in_target {n} (I : Incidence n) (j) :
    (I.fan.lastArc j).target = j := by
  cases h : I.fan.far j with
  | none => simp [Fan.lastArc,h,I.fan.nearTarget]
  | some e => simpa [Fan.lastArc,h] using I.fan.farTarget j e h

@[simp] theorem last_in_tail {n} (I : Incidence n) (j) :
    (I.fan.lastArc j).tail = (I.incoming j).last := by
  cases he : (I.incoming j).extra <;> simp [Fan.lastArc,fan,Ports.last,arrow,he]

end Incidence

def ArcSides.toSource {n I B} (S : @ArcSides n I B) (corners : CutCorners S) :
    @SourceSides n I.options B I.small I.fan where
  left e := S.left e.tail e.target
  right e := S.right e.tail e.target
  insideIn j e far := by
    have hit : (I.incoming j).extra.map (fun i => I.arrow i j) = some e := far
    obtain ⟨k,hk,rfl⟩ := Option.map_eq_some'.mp hit
    have t := I.fan.farTarget _ _ far
    rw [I.fan.nearTarget,t]; exact S.inPair j k hk
  insideOut i two := by
    have size : (I.outgoing i).size = 2 := two
    cases h : (I.outgoing i).extra with
    | none => simp [Ports.size,h] at size
    | some k => simpa [Ports.last,h] using S.outPair i k h
  around v := by
    have old := corners v
    cases inc : inFan v <;> cases out : outFan v <;>
      simp [inc,out,CutCorners,I.fan.nearTarget,afterIn,beforeIn,afterOut,beforeOut] at old ⊢ <;> exact old

end DiceReduction.Graph