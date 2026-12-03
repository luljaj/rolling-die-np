import DiceReduction.GraphIncidence

namespace DiceReduction.Graph
open Plane

/-- Original arc tails and heads retain their vertex names; each nonroot
vertex supplies one additional bridge tail and bridge head. -/
abbrev FanTag (n) := Sum (Main n) (Fin n)

def tailNum {n} : FanTag n → Fin (2*n+1)
  | .inl i => ⟨i.val,by have := i.isLt; omega⟩
  | .inr k => ⟨2*n-k.val,by omega⟩
def headNum {n} : FanTag n → Fin (2*n+1)
  | .inl i => ⟨2*n-i.val,by omega⟩
  | .inr k => ⟨k.val,by have := k.isLt; omega⟩

def tailTag {n} (i : Fin (2*n+1)) : FanTag n :=
  if h : i.val≤n then .inl ⟨i.val,by omega⟩ else .inr ⟨2*n-i.val,by omega⟩
def headTag {n} (j : Fin (2*n+1)) : FanTag n :=
  if h : j.val<n then .inr ⟨j.val,h⟩ else .inl ⟨2*n-j.val,by omega⟩

@[simp] theorem tail_cancel {n} (t : FanTag n) : tailTag (tailNum t) = t := by
  cases t with
  | inl v => simp [tailTag,tailNum,Nat.le_of_lt_succ v.isLt]
  | inr v =>
    have big : ¬ 2*n-v.val≤n := by have := v.isLt; omega
    simp [tailTag,tailNum,big]; apply Fin.ext; simp; omega

@[simp] theorem head_cancel {n} (t : FanTag n) : headTag (headNum t) = t := by
  cases t with
  | inl v =>
    have big : ¬ 2*n-v.val<n := by have := v.isLt; omega
    simp [headTag,headNum,big]; apply Fin.ext; simp; omega
  | inr v => simp [headTag,headNum,v.isLt]

@[simp] theorem tail_number {n} (i : Fin (2*n+1)) : tailNum (tailTag i)=i := by
  unfold tailTag; split <;> apply Fin.ext <;> simp [tailNum] <;> omega
@[simp] theorem head_number {n} (i : Fin (2*n+1)) : headNum (headTag i)=i := by
  unfold headTag; split <;> apply Fin.ext <;> simp [headNum] <;> omega

def oldTail {n} (i : Main n) := tailNum (Sum.inl i)
def oldHead {n} (i : Main n) := headNum (Sum.inl i)
def bridgeTail {n} (i : Fin n) := tailNum (Sum.inr i)
def bridgeHead {n} (i : Fin n) := headNum (Sum.inr i)

theorem oldTail_inj {n} ⦃i j : Main n⦄ (h : oldTail i=oldTail j) : i=j :=
  by simpa [oldTail] using congrArg tailTag h
theorem oldHead_inj {n} ⦃i j : Main n⦄ (h : oldHead i=oldHead j) : i=j :=
  by simpa [oldHead] using congrArg headTag h

@[simp] theorem decode_old_tail {n} (u : Main n) : unnumber (oldTail u).castSucc = .outgoing u := by
  rw [show (oldTail u).castSucc = number (.outgoing u) from rfl,unnumber_number]
@[simp] theorem decode_old_head {n} (u : Main n) : unnumber (oldHead u).succ = .incoming u := by
  have iden : (oldHead u).succ = number (.incoming u) := by
    apply Fin.ext; simp [oldHead,headNum,number]; have := u.isLt; omega
  rw [iden,unnumber_number]
@[simp] theorem decode_bridge_tail {n} (k : Fin n) : unnumber (bridgeTail k).castSucc = .incoming k.succ := by
  have iden : (bridgeTail k).castSucc = number (.incoming k.succ) := by
    apply Fin.ext; simp [bridgeTail,tailNum,number]
  rw [iden,unnumber_number]
@[simp] theorem decode_bridge_head {n} (k : Fin n) : unnumber (bridgeHead k).succ = .outgoing k.succ := by
  have iden : (bridgeHead k).succ = number (.outgoing k.succ) := rfl
  rw [iden,unnumber_number]

namespace Incidence

def cutOutAt {n} (I : Incidence (n+1)) : FanTag n → Ports (Fin (2*n+1))
  | .inl u => (I.outgoing u).map oldHead oldHead_inj
  | .inr k => .single (bridgeHead k)

def cutInAt {n} (I : Incidence (n+1)) : FanTag n → Ports (Fin (2*n+1))
  | .inl v => (I.incoming v).map oldTail oldTail_inj
  | .inr k => .single (bridgeTail k)

def cut {n} (I : Incidence (n+1)) : Incidence (2*n+1) where
  outgoing i := I.cutOutAt (tailTag i)
  incoming j := I.cutInAt (headTag j)
  arcs i j := by
    obtain ⟨a,ha⟩ : ∃ a, tailNum a=i := ⟨_,tail_number i⟩
    obtain ⟨b,hb⟩ : ∃ b, headNum b=j := ⟨_,head_number j⟩
    subst i; subst j
    simp only [tail_cancel,head_cancel]
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        simp only [cutOutAt,cutInAt,Ports.map_list,List.mem_map]
        constructor
        · rintro ⟨w,h,e⟩; exact ⟨u,(I.arcs u v).mp (oldHead_inj e ▸ h),rfl⟩
        · rintro ⟨w,h,e⟩; exact ⟨v,(I.arcs u v).mpr (oldTail_inj e ▸ h),rfl⟩
      | inr k =>
        simp only [cutOutAt,cutInAt,Ports.map_list,List.mem_map]
        simp only [Ports.single,Ports.list,Option.toList_none,List.mem_singleton]
        constructor
        · rintro ⟨x,_,e⟩; have impossible := congrArg headTag e; simp [oldHead,oldTail,bridgeHead,bridgeTail] at impossible
        · intro e; have impossible := congrArg tailTag e; simp [oldHead,oldTail,bridgeHead,bridgeTail] at impossible
    | inr k =>
      cases b with
      | inl v =>
        simp only [cutOutAt,cutInAt,Ports.map_list,List.mem_map]
        simp only [Ports.single,Ports.list,Option.toList_none,List.mem_singleton]
        constructor
        · intro e; have impossible := congrArg headTag e; simp [oldHead,oldTail,bridgeHead,bridgeTail] at impossible
        · rintro ⟨x,_,e⟩; have impossible := congrArg tailTag e; simp [oldHead,oldTail,bridgeHead,bridgeTail] at impossible
      | inr l =>
        simp only [cutOutAt,cutInAt,Ports.single,Ports.list,Option.toList_none,List.mem_singleton]
        constructor
        · intro h
          have iden : l=k := by simpa [bridgeHead] using congrArg headTag h
          subst l; rfl
        · intro h
          have iden : k=l := by simpa [bridgeTail] using congrArg tailTag h
          subst l; rfl

def relation {n} (I : Incidence n) (i j : Fin n) := j∈(I.outgoing i).list

theorem cut_listed {n} (I : Incidence (n+1)) : ListsArcs I.cut.options (numberedCut I.relation) := by
  intro i j
  have opt : (∃ w, I.cut.options.dest i w = j) ↔ j ∈ (I.cut.outgoing i).list := by
    constructor
    · rintro ⟨w,rfl⟩; exact (I.cut.outgoing i).nth_mem _
    · intro mem; exact ⟨(I.cut.outgoing i).index j,(I.cut.outgoing i).index_value mem⟩
  rw [opt]
  obtain ⟨a,ha⟩ : ∃ a, tailNum a=i := ⟨_,tail_number i⟩
  obtain ⟨b,hb⟩ : ∃ b, headNum b=j := ⟨_,head_number j⟩
  subst i; subst j
  cases a with
  | inl u =>
    cases b with
    | inl v =>
      change CutArc _ _ (unnumber (oldTail u).castSucc) (unnumber (oldHead v).succ) ↔ _
      rw [decode_old_tail,decode_old_head]
      simp only [cut,tail_cancel,cutOutAt,Ports.map_list,List.mem_map]
      constructor
      · intro edge; cases edge with | old h => exact ⟨_,h,rfl⟩
      · rintro ⟨w,h,e⟩; exact .old (oldHead_inj e ▸ h)
    | inr k =>
      change CutArc _ _ (unnumber (oldTail u).castSucc) (unnumber (bridgeHead k).succ) ↔ _
      rw [decode_old_tail,decode_bridge_head]
      simp only [cut,tail_cancel,cutOutAt,Ports.map_list,List.mem_map]
      constructor
      · intro edge; cases edge
      · rintro ⟨w,_,e⟩; have impossible := congrArg headTag e; simp [oldHead] at impossible
  | inr k =>
    cases b with
    | inl v =>
      change CutArc _ _ (unnumber (bridgeTail k).castSucc) (unnumber (oldHead v).succ) ↔ _
      rw [decode_bridge_tail,decode_old_head]
      simp only [cut,tail_cancel,cutOutAt,Ports.single,Ports.list,Option.toList_none,List.mem_singleton]
      constructor
      · intro edge; cases edge
      · intro e; have impossible := congrArg headTag e; simp [bridgeHead] at impossible
    | inr l =>
      change CutArc _ _ (unnumber (bridgeTail k).castSucc) (unnumber (bridgeHead l).succ) ↔ _
      rw [decode_bridge_tail,decode_bridge_head]
      simp only [cut,tail_cancel,cutOutAt,Ports.single,Ports.list,Option.toList_none,List.mem_singleton]
      constructor
      · intro edge
        have bridge_eq {a b : Main n} (h : CutArc I.relation 0 (.incoming a) (.outgoing b)) : a=b := by cases h; rfl
        have eqv := Fin.succ_inj.mp (bridge_eq edge)
        subst l; rfl
      · intro e
        have iden : l=k := by simpa [bridgeHead] using congrArg headTag e
        subst l; exact .bridge (Fin.succ_ne_zero _)

end Incidence
end DiceReduction.Graph