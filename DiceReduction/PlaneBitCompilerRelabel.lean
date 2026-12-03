import DiceReduction.PlaneBitCompilerEncoding

namespace DiceReduction.Plane.BitCompiler
open Encoding

def renameDisk (f : A → B) (d : Disk A) : Disk B :=
  ⟨0,d.kind,d.pins.map f,by simp [d.size]⟩

private def hitMap (f : A → B) (g : X → Y) (h : Hit A X) : Hit B Y :=
  ⟨h.pre.map f,f h.val,h.post.map f,g h.info⟩

private theorem search_map (f : A → B) (g : X → Y) (s : A → Option X) (t : B → Option Y)
    (h : ∀ a, t (f a) = (s a).map g) (xs : List A) :
    search t (xs.map f) = (search s xs).map (hitMap f g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,search,h]
    cases ha : s a with
    | some v => rfl
    | none =>
      simp only [Option.map_none,ih]
      cases search s xs <;> rfl

private def mapAttachment (f : A → B) : Attachment A → Attachment B :=
  hitMap f (hitMap (renameDisk f) (hitMap f id))

private theorem attach_map [DecidableEq A] [DecidableEq B] (f : A → B)
    (inj : ∀ x y, f x = f y → x = y) (m : A → A) (m' : B → B) (mate : ∀ a, m' (f a) = f (m a))
    (xs : List A) (ds : List (Disk A)) :
    attachment m' (xs.map f) (ds.map (renameDisk f)) = (attachment m xs ds).map (mapAttachment f) := by
  apply search_map
  intro a
  apply search_map
  intro d
  rw [mate]
  apply search_map
  intro p
  by_cases eqv : p = m a
  · subst p; simp
  · have ne : f p ≠ f (m a) := fun eq => eqv (inj _ _ eq)
    simp [ne,eqv]

private def eraseId : Macro → Macro
  | .box _ k q o => .box 0 k q o
  | .join o => .join o

private def growMap (f : A → B) : Growth A → Growth B
  | .success cs ends => .success (cs.map eraseId) (ends.map f)
  | .disconnected => .disconnected
  | .fuelExhausted => .fuelExhausted

private theorem grow_map [DecidableEq A] [DecidableEq B] (f : A → B)
    (inj : ∀ x y, f x = f y → x = y) (m : A → A) (m' : B → B) (mate : ∀ a, m' (f a) = f (m a))
    (fuel : Nat) (xs : List A) (ds : List (Disk A)) :
    grow m' fuel (xs.map f) (ds.map (renameDisk f)) = growMap f (grow m fuel xs ds) := by
  induction fuel generalizing xs ds with
  | zero => cases ds <;> rfl
  | succ fuel ih =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      simp only [List.map_cons,grow]
      rw [← List.map_cons,attach_map f inj m m' mate]
      cases ha : attachment m xs (d::ds) with
      | none => rfl
      | some h =>
        have ends : openEnds (mapAttachment f h) = (openEnds h).map f := by simp [openEnds,mapAttachment,hitMap]
        have rest : remaining (mapAttachment f h) = (remaining h).map (renameDisk f) := by simp [remaining,mapAttachment,hitMap]
        simp only [Option.map_some',ends,rest,ih]
        cases grow m fuel (openEnds h) (remaining h) with
        | success cs ys => simp [growMap,additions,mapAttachment,hitMap,renameDisk,eraseId]
        | _ => rfl

private theorem split_map [DecidableEq A] [DecidableEq B] (f : A → B)
    (inj : ∀ x y, f x = f y → x = y) (a : A) (xs : List A) :
    splitAtMate (f a) (xs.map f) = (splitAtMate a xs).map (fun (u,v) => (u.map f,v.map f)) := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    by_cases eqv : y = a
    · subst y; simp [splitAtMate]
    · have ne : f y ≠ f a := fun eq => eqv (inj _ _ eq)
      simp only [List.map_cons,splitAtMate,eqv,ne,if_false,ih]
      cases splitAtMate a xs <;> rfl

private theorem caps_map [DecidableEq A] [DecidableEq B] (f : A → B)
    (inj : ∀ x y, f x = f y → x = y) (m : A → A) (m' : B → B) (mate : ∀ a, m' (f a) = f (m a))
    (n o : Nat) (xs : List A) :
    capPositions m' n o (xs.map f) = capPositions m n o xs := by
  induction n generalizing o xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      simp only [List.map_cons,capPositions,mate,split_map f inj]
      cases splitAtMate (m a) xs with
      | none => rfl
      | some p => rcases p with ⟨u,v⟩; simp [ih]

theorem compile_events_map [DecidableEq A] [DecidableEq B] (f : A → B)
    (inj : ∀ x y, f x = f y → x = y) (m : A → A) (m' : B → B) (mate : ∀ a, m' (f a) = f (m a))
    (ds : List (Disk A)) :
    (compileDisks m' (ds.map (renameDisk f))).map (·.flatMap Macro.events) =
      (compileDisks m ds).map (·.flatMap Macro.events) := by
  cases ds with
  | nil => rfl
  | cons d ds =>
    simp only [List.map_cons,compileDisks, List.length_map]
    rw [show (renameDisk f d).pins = d.pins.map f from rfl]
    rw [grow_map f inj m m' mate]
    cases grow m ds.length d.pins ds with
    | fuelExhausted | disconnected => rfl
    | success cs xs =>
      simp only [growMap,List.length_map,caps_map f inj m m' mate]
      cases capPositions m xs.length 0 xs with
      | none => rfl
      | some caps =>
        have erase : ∀ c, (eraseId c).events = c.events := by intro c; cases c <;> rfl
        have ecs : (cs.map eraseId).flatMap Macro.events = cs.flatMap Macro.events := by
          induction cs with
          | nil => rfl
          | cons c cs ih => simp only [List.map_cons,List.flatMap_cons,erase,ih]
        simp [List.flatMap_append, ecs, Macro.events,renameDisk]

end DiceReduction.Plane.BitCompiler
