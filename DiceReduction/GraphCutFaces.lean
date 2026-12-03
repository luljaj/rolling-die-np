import DiceReduction.GraphArcSides

namespace DiceReduction.Graph

/-- Deleting the root bridge glues its two old side labels. -/
def ArcSides.merge {n I B} [DecidableEq B] (S : @ArcSides (n+1) I B) (x : B) :=
  if x = S.afterOut 0 then S.beforeOut 0 else x

def cutLabel {n B} (vertex : Main n → Main n → B) (bridge : Fin n → B) (base : B)
    (i j : Fin (2*n+1)) : B :=
  match tailTag i,headTag j with
  | .inl u,.inl v => vertex u v
  | .inr k,_ => bridge k
  | _, _ => base

def ArcSides.cut {n I B} [DecidableEq B] (S : @ArcSides (n+1) I B) : ArcSides I.cut B where
  left i j := S.merge (cutLabel S.left (fun k => S.afterIn k.succ) (S.beforeOut 0) i j)
  right i j := S.merge (cutLabel S.right (fun k => S.beforeIn k.succ) (S.beforeOut 0) i j)
  inPair j k far := by
    obtain ⟨t,rfl⟩ : ∃ t, headNum t=j := ⟨_,head_number j⟩
    cases t with
    | inl v =>
      simp only [Incidence.cut,head_cancel,Incidence.cutInAt,Ports.map] at far ⊢
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some'.mp far
      change S.merge (cutLabel _ _ _ (oldTail (I.incoming v).first) (oldHead v)) = _
      simpa [cutLabel,oldTail,oldHead] using congrArg S.merge (S.inPair v u hu)
    | inr k' => simp [Incidence.cut,Incidence.cutInAt,Ports.single] at far
  outPair i k far := by
    obtain ⟨t,rfl⟩ : ∃ t, tailNum t=i := ⟨_,tail_number i⟩
    cases t with
    | inl u =>
      simp only [Incidence.cut,tail_cancel,Incidence.cutOutAt,Ports.map] at far ⊢
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some'.mp far
      change S.merge (cutLabel _ _ _ (oldTail u) (oldHead (I.outgoing u).first)) = _
      simpa [cutLabel,oldTail,oldHead] using congrArg S.merge (S.outPair u v hv)
    | inr k' => simp [Incidence.cut,Incidence.cutOutAt,Ports.single] at far

@[simp] theorem cut_before_out {n I B} [DecidableEq B] (S : @ArcSides (n+1) I B) (i) :
    S.cut.beforeOut (oldTail i) = S.merge (S.beforeOut i) := by
  simp [ArcSides.beforeOut,ArcSides.cut,Incidence.cut,Incidence.cutOutAt,Ports.map,cutLabel,oldTail,oldHead]
@[simp] theorem cut_after_out {n I B} [DecidableEq B] (S : @ArcSides (n+1) I B) (i) :
    S.cut.afterOut (oldTail i) = S.merge (S.afterOut i) := by
  simp [ArcSides.afterOut,ArcSides.cut,Incidence.cut,Incidence.cutOutAt,cutLabel,oldTail,oldHead]
@[simp] theorem cut_before_in {n I B} [DecidableEq B] (S : @ArcSides (n+1) I B) (i) :
    S.cut.beforeIn (oldHead i) = S.merge (S.beforeIn i) := by
  simp [ArcSides.beforeIn,ArcSides.cut,Incidence.cut,Incidence.cutInAt,Ports.map,cutLabel,oldTail,oldHead]
@[simp] theorem cut_after_in {n I B} [DecidableEq B] (S : @ArcSides (n+1) I B) (i) :
    S.cut.afterIn (oldHead i) = S.merge (S.afterIn i) := by
  simp [ArcSides.afterIn,ArcSides.cut,Incidence.cut,Incidence.cutInAt,cutLabel,oldTail,oldHead]

@[simp] theorem cut_bridge_before_out {n I B} [DecidableEq B] (S : @ArcSides (n+1) I B) (k) :
    S.cut.beforeOut (bridgeTail k) = S.merge (S.afterIn k.succ) := by
  simp [ArcSides.beforeOut,ArcSides.cut,Incidence.cut,Incidence.cutOutAt,Ports.single,cutLabel,bridgeTail,bridgeHead]
@[simp] theorem cut_bridge_after_out {n I B} [DecidableEq B] (S : @ArcSides (n+1) I B) (k) :
    S.cut.afterOut (bridgeTail k) = S.merge (S.beforeIn k.succ) := by
  simp [ArcSides.afterOut,ArcSides.cut,Incidence.cut,Incidence.cutOutAt,Ports.single,Ports.last,cutLabel,bridgeTail,bridgeHead]
@[simp] theorem cut_bridge_before_in {n I B} [DecidableEq B] (S : @ArcSides (n+1) I B) (k) :
    S.cut.beforeIn (bridgeHead k) = S.merge (S.beforeIn k.succ) := by
  simp [ArcSides.beforeIn,ArcSides.cut,Incidence.cut,Incidence.cutInAt,Ports.single,cutLabel,bridgeTail,bridgeHead]
@[simp] theorem cut_bridge_after_in {n I B} [DecidableEq B] (S : @ArcSides (n+1) I B) (k) :
    S.cut.afterIn (bridgeHead k) = S.merge (S.afterIn k.succ) := by
  simp [ArcSides.afterIn,ArcSides.cut,Incidence.cut,Incidence.cutInAt,Ports.single,Ports.last,cutLabel,bridgeTail,bridgeHead]

theorem out_at_outgoing {n} (v : Main n) : outFan (number (.outgoing v)) = some (oldTail v) :=
  out_iff.mpr rfl
theorem in_at_incoming {n} (v : Main n) : inFan (number (.incoming v)) = some (oldHead v) := by
  apply in_iff.mpr; apply Fin.ext; simp [oldHead,headNum,number]; have := v.isLt; omega
theorem in_at_outgoing {n} (k : Fin n) : inFan (number (.outgoing k.succ)) = some (bridgeHead k) :=
  in_iff.mpr rfl
theorem out_at_incoming {n} (k : Fin n) : outFan (number (.incoming k.succ)) = some (bridgeTail k) := by
  apply out_iff.mpr; apply Fin.ext; simp [bridgeTail,tailNum,number]

theorem ArcSides.cut_corners {n I B} [DecidableEq B] (S : @ArcSides (n+1) I B)
    (old : ClosedCorners S) : CutCorners S.cut := by
  intro v
  obtain ⟨t,rfl⟩ : ∃ t, number t=v := ⟨_,number_unnumber v⟩
  have root : S.merge (S.afterOut 0) = S.merge (S.beforeOut 0) := by
    by_cases same : S.beforeOut 0=S.afterOut 0 <;> simp [merge,same]
  cases t with
  | outgoing u =>
    refine Fin.cases ?_ (fun k => ?_) u
    · have noIn : inFan (number (.outgoing (0 : Main n))) = none := by simp [number,inFan]
      rw [noIn,out_at_outgoing]; simpa only [cut_after_out,cut_before_out] using root
    · simp [in_at_outgoing,out_at_outgoing,(old k.succ).1,(old k.succ).2]
  | incoming u =>
    refine Fin.cases ?_ (fun k => ?_) u
    · have noOut : outFan (number (.incoming (0 : Main n))) = none := by simp [number,outFan]
      rw [noOut,in_at_incoming]; simpa only [cut_after_in,cut_before_in,(old 0).1,← (old 0).2] using root.symm
    · simp [in_at_incoming,out_at_incoming]

end DiceReduction.Graph