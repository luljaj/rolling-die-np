import DiceReduction.PlaneBitCompilerRelabel
import DiceReduction.GraphBitContacts

namespace DiceReduction.Plane.BitCompiler
open Graph GraphBit

private theorem pairs_map (f : A → Nat) (xs : List A) :
    ringPairs (xs.map f) = (ringPairs xs).map (Prod.map f f) := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    change (List.map f (a::xs)).zip ((xs.map f) ++ [f a]) = _
    rw [show xs.map f ++ [f a] = (xs ++ [a]).map f by simp, List.zip_map]
    rfl

private theorem tableMap (rows : List (List A)) (f : A → Nat) :
    (rows.map (List.map f)).flatMap ringPairs = (rows.flatMap ringPairs).map (Prod.map f f) := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp [ih,pairs_map]

private def pinCode (f : Contact O → Nat) : Pin O → Key
  | .even c => (false,f c)
  | .odd c => (true,f c)

private theorem lookupLink (table : List (Nat × Nat)) (source target : (Nat × Nat) → Nat) (u v : Nat)
    (ex : ∃ p ∈ table, source p = u)
    (ok : ∀ p ∈ table, source p = u → target p = v) :
    (((table.find? (fun p => source p == u)).map target).getD u) = v := by
  cases h : table.find? (fun p => source p == u) with
  | none =>
    obtain ⟨p,hp,eqv⟩ := ex
    have fail := List.find?_eq_none.mp h p hp
    simp [eqv] at fail
  | some p =>
    have hp := List.find?_some h
    exact ok p (List.mem_of_find?_eq_some h) (beq_iff_eq.mp (show (source p == u) = true from hp))

theorem numericMate_pin {n O} (L : @DiskLists n O) (f : Contact O → Nat)
    (inj : ∀ a b, f a = f b → a = b) (p : Pin O) :
    numericMate ((rings L).map (List.map f)) (pinCode f p) = pinCode f (exterior L.order p) := by
  let t := ((rings L).flatMap ringPairs).map (Prod.map f f)
  have mem (a b) (eqv : L.next a = b) : (f a,f b) ∈ t :=
    List.mem_map.mpr ⟨(a,b), (table_of_rings L a b).mpr eqv, rfl⟩
  have valid (p) (hp : p ∈ t) : ∃ a, p = (f a,f (L.next a)) := by
    obtain ⟨⟨a,b⟩,ab,rfl⟩ := List.mem_map.mp hp
    exact ⟨a,congrArg (fun z => (f a, f z)) ((table_of_rings L a b).mp ab).symm⟩
  cases p with
  | even c =>
    simp only [numericMate,pinCode,exterior,tableMap,Bool.false_eq_true,if_false,Bool.not_false,Prod.mk.injEq,true_and]
    apply lookupLink t Prod.fst Prod.snd _ _
    · exact ⟨_, mem c (L.next c) rfl, rfl⟩
    · intro p hp he
      obtain ⟨a,rfl⟩ := valid p hp
      exact congrArg (fun a => f (L.next a)) (inj a c he)
  | odd c =>
    simp only [numericMate,pinCode,exterior,tableMap,if_true,Bool.not_true,Prod.mk.injEq,true_and]
    apply lookupLink t Prod.snd Prod.fst _ _
    · exact ⟨_,mem (prevContact L.order c) c (next_previous L.order c),rfl⟩
    · intro p hp he
      obtain ⟨a,rfl⟩ := valid p hp
      have eqv := inj (L.next a) c he
      exact congrArg f (L.order.inj _ _ (eqv.trans (next_previous L.order c).symm))

theorem sweep_graphScene {n} (t : AdjacencyTables (n+1)) :
    let i := t.incidence.cut
    sweepBits (graphScene t) = ((compileDisks (exterior i.fan.lists.order) (boxes i.small)).map
      (fun cs => BoardBit.encodeEvents (cs.flatMap Macro.events))).getD [] := by
  dsimp only
  let i := t.incidence.cut
  let rows := (rings i.fan.lists).map (List.map (contactKey i))
  let f := pinCode (contactKey i)
  have inj (p q : Pin i.options) (h : f p = f q) : p = q := by
    cases p <;> cases q <;> simp [f,pinCode] at h ⊢ <;> exact contactKey_inj i h
  have bridge := compile_events_map f inj (exterior i.fan.lists.order) (numericMate rows)
    (numericMate_pin i.fan.lists _ fun _ _ => contactKey_inj i) (boxes i.small)
  have same : (numericBoxes i).map noId = (boxes i.small).map (renameDisk f) := by
    simp only [numericBoxes,List.map_map]
    apply List.map_congr_left
    intro d _
    have eqf : pinKey i = f := by funext p; cases p <;> rfl
    simp [Function.comp_def,noId,renameDisk,eqf]
  change sweepBits (encodeScene rows (numericBoxes i)) = _
  rw [sweepBits,scene_roundtrip,same]
  unfold sceneEvents
  cases ha : compileDisks (numericMate rows) ((boxes i.small).map (renameDisk f)) <;>
    cases hb : compileDisks (exterior i.fan.lists.order) (boxes i.small) <;>
    simp [ha,hb,i] at bridge ⊢ <;> simp_all

end DiceReduction.Plane.BitCompiler
