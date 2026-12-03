import DiceReduction.Bottom

namespace DiceReduction.StrandCounts
open Strip

def nextBits (bs : List Bool) : Event → List Bool
  | .switch _ => bs.tail
  | _ => bs

def absStep (bs : List Bool) : Event → Op
  | .birth i => atLane i cup
  | .death i => atLane i cap
  | .switch i => atLane i (switchAction (bs.headD false))

def abstractRun : List Bool → List Event → State → State
  | _, [], f => f
  | bs, e::es, f => abstractRun (nextBits bs e) es (absStep bs e f)

def gateBits (bs : List Bool) : Gate → List Bool
  | .switch _ => bs.tail
  | .rigid _ => bs

def skipBits : List Bool → List Gate → List Bool
  | bs, [] => bs
  | bs, g::gs => skipBits (gateBits bs g) gs

def gateRun : List Bool → List Gate → State → State
  | _, [], f => f
  | bs, g::gs, f => gateRun (gateBits bs g) gs (applyGate (bs.headD false) switchAction g f)

theorem gateRun_append (bs : List Bool) (l r : List Gate) (f : State) :
    gateRun bs (l++r) f = gateRun (skipBits bs l) r (gateRun bs l f) := by
  induction l generalizing bs f with
  | nil => rfl
  | cons g l ih => exact ih _ _

private theorem allRigid (bs : List Bool) (ids : List Nat) (f : State) :
    gateRun bs (ids.map Gate.rigid) f = runRigid ids f ∧
    skipBits bs (ids.map Gate.rigid) = bs := by
  induction ids generalizing f with
  | nil => exact ⟨rfl,rfl⟩
  | cons i ids ih => exact ih _

private theorem expansion_modes (a : Nat) (bs : List Bool) (e : Event) (f : State) :
    gateRun bs (expand a e) f = runGates (bs.headD false) (expand a e) f ∧
    skipBits bs (expand a e) = nextBits bs e := by
  have rigid (ids : List Nat) :
      gateRun bs (ids.map Gate.rigid) f = runGates (bs.headD false) (ids.map Gate.rigid) f ∧
      skipBits bs (ids.map Gate.rigid) = bs := by
    have eq : runGates (bs.headD false) (ids.map Gate.rigid) f = runRigid ids f := by
      simp [runGates,runRigid,List.foldl_map,applyGate]
    exact ⟨(allRigid bs ids f).1.trans eq.symm,(allRigid bs ids f).2⟩
  cases e with
  | birth i =>
    simpa [expand,List.map_map,Function.comp_def,nextBits] using
      rigid ((List.range (a-i)).map fun j => a-1-j)
  | death i =>
    simpa [expand,List.map_map,Function.comp_def,nextBits] using
      rigid (i :: ((List.range (a-(i+2))).map fun j => i+1+j))
  | switch i => exact ⟨rfl,rfl⟩

/-- Complete bank invariant, including the final closure. The same tape of
    arbitrary switch settings is read in both computations. -/
theorem lower_preserves (es : List Event) (width active banked : Nat) (bs : List Bool)
    (gs : List Gate) (f : State) (live : AtLeast active f)
    (room : width = active+2*banked) (enough : peak active es ≤ width)
    (ok : lower width active es = some gs) :
    close (width/2) (gateRun bs gs (bank active banked f)) = abstractRun bs es f [] := by
  match es with
  | [] => simp [lower] at ok
  | [e] =>
    unfold lower at ok
    split at ok
    next yes =>
      simp at yes
      obtain ⟨rfl,rfl⟩ := yes
      cases ok
      have half : width/2 = banked+1 := by omega
      rw [half]
      simp only [Nat.add_sub_cancel]
      have ids : (List.range banked).map (fun j => Gate.rigid (2*j+1)) =
          (oddGates banked).map Gate.rigid := by simp [oddGates,List.map_map,Function.comp_def]
      rw [ids,(allRigid _ _ _).1,bottom_closure _ _ live]
      rfl
    · contradiction
  | e::e'::es =>
    have nextBound : peak (after active e) (e'::es) ≤ width :=
      Nat.le_trans (Nat.le_max_right _ _) enough
    have nextFits := Nat.le_trans (peak_ge _ _) nextBound
    cases q : lower width (after active e) (e'::es) with
    | none => simp [lower,q] at ok
    | some tail =>
      simp [lower,q] at ok
      obtain ⟨legal,rfl⟩ := ok
      rw [gateRun_append,(expansion_modes active bs e (bank active banked f)).1,
        (expansion_modes active bs e (bank active banked f)).2]
      change _ = abstractRun _ (e'::es) (absStep bs e f) []
      cases e with
      | birth i =>
        simp [after] at nextFits
        simp [usable] at legal
        cases banked with
        | zero => omega
        | succ k =>
          have support : AtLeast active (bank active k f) := fun xs h =>
            bank_support active k live xs (by omega)
          rw [birth_expansion legal _ _ _ support]
          exact lower_preserves _ width (active+2) k _ tail _ (cup_support i active live)
            (by omega) nextBound q
      | death i =>
        simp [usable] at legal
        rw [death_expansion legal]
        have plus : (active-2)+2=active := by omega
        have nextLive := cap_support i (active-2) (f := f) (plus ▸ live)
        exact lower_preserves _ width (active-2) (banked+1) _ tail _ nextLive
          (by omega) nextBound q
      | switch i =>
        simp [usable] at legal
        rw [switch_expansion legal]
        exact lower_preserves _ width active banked _ tail _ (switch_support _ i active live)
          room nextBound q

def emptyState : State
  | [] => 1
  | _ :: _ => 0

theorem peak_even (a : Nat) (es : List Event) (he : a%2=0) : peak a es % 2 = 0 := by
  induction es generalizing a with
  | nil => exact he
  | cons e es ih =>
    have ev : after a e % 2=0 := by cases e <;> simp [after] <;> omega
    have rec := ih (after a e) ev
    unfold peak
    rcases Nat.le_total a (peak (after a e) es) with h | h
    · simpa [Nat.max_eq_right h] using rec
    · simpa [Nat.max_eq_left h] using he

/-- All circle-coloring counts agree between the abstract stream and the
    actually compiled fixed-width strip, including decided yes/no words. -/
theorem compile_preserves {es : List Event} {width : Nat} {gs : List Gate}
    (h : compile es = some (width,gs)) (bs : List Bool) :
    close (width/2) (gateRun bs gs (bank 0 (width/2) emptyState)) =
    abstractRun bs es emptyState [] := by
  cases q : lower (max 6 (peak 0 es)) 0 es with
  | none => simp [compile,q] at h
  | some tail =>
    simp [compile,q] at h
    obtain ⟨rfl,rfl⟩ := h
    have e := peak_even 0 es rfl
    have ev : max 6 (peak 0 es) % 2 = 0 := by
      cases Nat.le_total 6 (peak 0 es) with
      | inl h => simpa [Nat.max_eq_right h] using e
      | inr h => simp [Nat.max_eq_left h]
    apply lower_preserves _ _ _ _ _ _ _ (fun _ h => by omega) _ (Nat.le_max_right _ _) q
    omega

end DiceReduction.StrandCounts
