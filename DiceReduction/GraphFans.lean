import DiceReduction.GraphFaces

namespace DiceReduction.Graph
open Plane

/-- A source arc occurrence, prior to switching. -/
structure Arrow {n} (O : Options n) where
  tail : Fin n
  choice : Fin (O.arity tail)
deriving DecidableEq

def Arrow.target {n O} (e : @Arrow n O) := O.dest e.tail e.choice
def Arrow.finger {n O} (e : @Arrow n O) (b : Bool) : Contact O := .finger e.tail e.choice b

/-- The clockwise incoming fan at a source vertex has one or two arcs.
The clockwise outgoing fan is the order of the indices in Options. -/
structure Fan {n} (O : Options n) where
  near : Fin n → Arrow O
  far : Fin n → Option (Arrow O)
  nearTarget : ∀ j, (near j).target = j
  farTarget : ∀ j e, far j = some e → e.target = j
  different : ∀ j, far j ≠ some (near j)
  all : ∀ e, e = near e.target ∨ far e.target = some e
  side : ∀ e : Arrow O, O.mainSlot e.tail e.choice = decide (e = near e.target)

def startArc {n O} (small : @Small n O) (i : Fin n) : Arrow O := ⟨i, first small i⟩
def endArc {n O} (small : @Small n O) (i : Fin n) : Arrow O := ⟨i, second small i⟩
def Fan.lastArc {n O} (F : @Fan n O) (j : Fin n) := (F.far j).getD (F.near j)

/-- The outgoing and incoming fan indices of a vertex of the cut
source graph. Vertex 0 has no incoming fan and vertex n has no outgoing fan. -/
def outFan {n} (v : Main n) : Option (Fin n) :=
  if h : v.val<n then some ⟨v.val,h⟩ else none

def inFan {n} (v : Main n) : Option (Fin n) :=
  if h : 0<v.val then some ⟨v.val-1, by have := v.isLt; omega⟩ else none

@[simp] theorem out_cast {n} (i : Fin n) : outFan i.castSucc = some i := by simp [outFan,i.isLt]
@[simp] theorem in_succ {n} (i : Fin n) : inFan i.succ = some i := by simp [inFan]

theorem out_iff {n} {v : Main n} {i : Fin n} : outFan v = some i ↔ i.castSucc = v := by
  constructor
  · unfold outFan; split <;> simp_all; intro eqv; exact Fin.ext (congrArg Fin.val eqv).symm
  · rintro rfl; exact out_cast i

theorem in_iff {n} {v : Main n} {j : Fin n} : inFan v = some j ↔ j.succ = v := by
  constructor
  · unfold inFan; split
    · intro eqv
      have val := congrArg Fin.val (Option.some.inj eqv)
      apply Fin.ext
      simp only [Fin.val_succ] at *
      omega
    · simp
  · rintro rfl; exact in_succ j

/-- Each incoming edge carries two parallel fingers. At a target with
two incoming edges the two inner fingers attach to its proxy, while
the two outer fingers attach to its main disk. -/
def Fan.mainContacts {n O} (F : @Fan n O) (j : Fin n) : List (Contact O) :=
  [(F.near j).finger true] ++ (F.far j).toList.map (fun e => e.finger false)

def Fan.proxyContacts {n O} (F : @Fan n O) (j : Fin n) : List (Contact O) :=
  [(F.near j).finger false] ++ (F.far j).toList.map (fun e => e.finger true)

def Fan.ring {n O} (F : @Fan n O) : Vertex n → List (Contact O)
  | .main v => .mark (.main v) ::
      (outFan v).toList.map Contact.root ++ (inFan v).toList.flatMap F.mainContacts
  | .proxy j => .mark (.proxy j) :: F.proxyContacts j

theorem Fan.near_disk {n O} (F : @Fan n O) (j : Fin n) (b : Bool) :
    disk ((F.near j).finger b) = if b then .main j.succ else .proxy j := by
  have slot := F.side (F.near j)
  rw [F.nearTarget] at slot
  cases b <;> simp [Arrow.finger,disk,slot] <;> exact F.nearTarget _

theorem Fan.far_disk {n O} (F : @Fan n O) {j e} (far : F.far j=some e) (b : Bool) :
    disk (e.finger b) = if b then .proxy j else .main j.succ := by
  have target := F.farTarget _ _ far
  have ne : e ≠ F.near j := fun eqv => F.different j (eqv ▸ far)
  have slot := F.side e
  rw [target] at slot
  cases b <;> simp [Arrow.finger,disk,slot,ne] <;> exact target

theorem Fan.near_main {n O} (F : @Fan n O) (v : Main n) (j : Fin n) (hj : inFan v = some j) :
    (F.near j).finger true ∈ F.ring (.main v) := by simp [Fan.ring,hj,mainContacts]
theorem Fan.far_main {n O} (F : @Fan n O) (v : Main n) (j : Fin n) (hj : inFan v = some j)
    (e) (he : F.far j=some e) : e.finger false ∈ F.ring (.main v) := by
  simp [Fan.ring,hj,mainContacts,he]
theorem Fan.near_proxy {n O} (F : @Fan n O) (j : Fin n) :
    (F.near j).finger false ∈ F.ring (.proxy j) := by simp [Fan.ring,proxyContacts]
theorem Fan.far_proxy {n O} (F : @Fan n O) (j : Fin n) (e) (he : F.far j=some e) :
    e.finger true ∈ F.ring (.proxy j) := by simp [Fan.ring,proxyContacts,he]

private theorem marked_fingers {n O} (b : Bool) (F : @Fan n O) (j : Fin n) {c : Contact O}
    (h : c ∈ if b then F.mainContacts j else F.proxyContacts j) :
    disk c = if b then .main j.succ else .proxy j := by
  cases far : F.far j with
  | none =>
    cases b <;> simp [Fan.mainContacts,Fan.proxyContacts,far] at h <;> subst c <;> simp [F.near_disk]
  | some e =>
    cases b <;> simp [Fan.mainContacts,Fan.proxyContacts,far] at h <;> obtain rfl|rfl := h <;>
      simp [F.near_disk,F.far_disk far]

theorem Fan.ring_belongs {n O} (F : @Fan n O) (v : Vertex n) (c : Contact O) :
    c ∈ F.ring v ↔ disk c = v := by
  constructor
  · intro h
    cases v with
    | main v =>
      simp only [Fan.ring,List.mem_cons,List.mem_append] at h
      rcases h with (rfl|root)|finger
      · rfl
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp root
        exact congrArg Vertex.main (out_iff.mp (Option.mem_toList.mp hi))
      · obtain ⟨j,hj,hc⟩ := List.mem_flatMap.mp finger
        simpa [in_iff.mp (Option.mem_toList.mp hj)] using marked_fingers true F j hc
    | proxy j =>
      rcases List.mem_cons.mp h with rfl|f
      · rfl
      · exact marked_fingers false F j f
  · rintro rfl
    cases c with
    | mark v => cases v <;> simp [Fan.ring,disk]
    | root i => simp [Fan.ring,disk]
    | finger i w b =>
      let e : Arrow O := ⟨i,w⟩
      change e.finger b ∈ F.ring (disk (e.finger b))
      rcases F.all e with near|far
      · generalize eqj : e.target = j at near
        rw [near,F.near_disk]
        cases b with
        | false => exact F.near_proxy j
        | true => exact F.near_main _ _ (in_succ j)
      · rw [F.far_disk far]
        cases b with
        | false => exact F.far_main _ _ (in_succ _) _ far
        | true => exact F.far_proxy _ _ far

private theorem ring_unique {n O} (F : @Fan n O) (v : Vertex n) : (F.ring v).Nodup := by
  cases v with
  | main v =>
    cases o : outFan v <;> cases inc : inFan v with
    | none => simp [Fan.ring,o,inc,List.nodup_cons]
    | some j =>
      cases far : F.far j <;> simp [Fan.ring,Fan.mainContacts,Arrow.finger,o,inc,far,List.nodup_cons]
  | proxy j =>
    cases far : F.far j <;> simp [Fan.ring,Fan.proxyContacts,Arrow.finger,far,List.nodup_cons]

def Fan.lists {n O} (F : @Fan n O) : DiskLists O := ⟨F.ring,ring_unique F,F.ring_belongs⟩

end DiceReduction.Graph