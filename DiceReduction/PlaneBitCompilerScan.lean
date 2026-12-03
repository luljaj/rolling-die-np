import DiceReduction.PlaneBitCompilerEncoding
import DiceReduction.BitStreamMachine

namespace DiceReduction.Plane.BitCompiler
open Cook Cook.Bit Cook.Bit.DRoutine Cook.Tape.Stacks Encoding

/-- Move a self-delimiting record from an input cursor onto a reverse accumulator. -/
def advance (m : Mem k) (src dst : Fin k) (rest word : Bits) : Mem k :=
  mset (mset m src rest) dst (word.reverse ++ m dst)

theorem advance_next (m : Mem k) {s d : Fin k} (ne : s ≠ d) (more tail a b : Bits) :
    advance (advance m s d more a) s d tail b = advance m s d tail (a++b) := by
  simp only [advance,mset_same,List.reverse_append,List.append_assoc]
  rw [mset_comm _ ne.symm,mset_mset_same,mset_mset_same]

structure Scanner (s d : Fin k) (enc : A → Bits) where
  code : DRoutine k Unit
  rate : Nat
  run : ∀ a (tail : Bits) (m : Mem k), m s = enc a ++ tail →
    code.Within m (rate*((enc a).length+1)) () (advance m s d tail (enc a))

namespace Scanner
variable {s d : Fin k}

private def bitAction (d : Fin k) : Option Bool → DRoutine k Unit
  | some b => push d b
  | none => pure ()

def bit (s d : Fin k) (ne : s ≠ d) : Scanner s d (fun b : Bool => [b]) where
  code := bind (pop s) (bitAction d)
  rate := 1
  run b tail m h := by
    have read := within_pop_cons s h
    have write := within_push d b (mset m s tail)
    simp only [mset_other _ ne.symm] at write
    exact Within.bind (f := bitAction d) read write

def unit (s d : Fin k) : Scanner s d (fun _ : Unit => []) where
  code := pure ()
  rate := 1
  run _ tail m hm := by
    simp only [List.nil_append] at hm
    simp [advance,mset_self_eq m s hm,mset_self_eq,within_pure]

def adapt {f : A → Bits} {g : B → Bits} (p : Scanner s d f) (pack : B → A)
    (eqv : ∀ x, g x = f (pack x)) : Scanner s d g where
  code := p.code
  rate := p.rate
  run b t m h := by rw [eqv] at h ⊢; exact p.run _ _ _ h

def cat {f : A → Bits} {g : B → Bits} (ne : s ≠ d) (P : Scanner s d f) (Q : Scanner s d g) :
    Scanner s d (fun x : A × B => f x.1 ++ g x.2) where
  code := seq P.code Q.code
  rate := P.rate + Q.rate
  run := by
    rintro ⟨a,b⟩ t m h
    have ra := P.run a (g b ++ t) m (by simpa [List.append_assoc] using h)
    have rb := Q.run b t (advance m s d (g b ++ t) (f a)) (by simp [advance,ne])
    rw [advance_next m ne] at rb
    have pa := Nat.mul_le_mul_left P.rate (show (f a).length+1 ≤ (f a ++ g b).length+1 by simp)
    have pb := Nat.mul_le_mul_left Q.rate (show (g b).length+1 ≤ (f a ++ g b).length+1 by simp)
    apply (ra.seq rb).mono
    rw [Nat.add_mul]; exact Nat.add_le_add pa pb

/-- Copy the tag and return its value in finite control. -/
private def flagAction (d : Fin k) : Option Bool → DRoutine k Bool
  | some b => seq (push d b) (pure b)
  | none => pure false

private def flag (s d : Fin k) := bind (pop s) (flagAction d)

private theorem flag_run (s d : Fin k) (ne : s ≠ d) (b : Bool) (tail : Bits) (m : Mem k)
    (hm : m s = b::tail) : (flag s d).Within m 3 b (advance m s d tail [b]) := by
  have step := within_push d b (mset m s tail)
  simp only [mset_other _ ne.symm] at step
  exact Within.bind (f:=flagAction d) (within_pop_cons s hm) (step.seq (within_pure _ _))

private def listAction (body : DRoutine k Unit) : Bool → DRoutine k (Option Unit)
  | true => seq body (pure none)
  | false => pure (some ())

def list {f : A → Bits} (ne : s ≠ d) (p : Scanner s d f) : Scanner s d (encodeList f) where
  code := loop (bind (flag s d) (listAction p.code))
  rate := p.rate + 4
  run := by
    intro xs tail m hm
    induction xs generalizing m with
    | nil =>
      exact (Within.loop_done (Within.bind (f:=listAction p.code) (flag_run s d ne false tail m hm)
        (within_pure _ _))).mono (by simp [encodeList]; omega)
    | cons x xs ih =>
      let rest := encodeList f xs ++ tail
      have hf := flag_run s d ne true (f x ++ rest) m (by simpa [rest,encodeList,List.append_assoc] using hm)
      let m1 := advance m s d (f x ++ rest) [true]
      have hi := p.run x rest m1 (by simp [m1,advance,ne])
      let m2 := advance m1 s d rest (f x)
      have hr := ih m2 (by simp [m2,rest,advance,ne])
      have step := Within.bind (f:=listAction p.code) hf (hi.seq (within_pure none m2))
      have full := Within.loop_more step hr
      simp only [m1,m2] at full
      rw [advance_next _ ne,advance_next _ ne] at full
      apply full.mono
      simp only [encodeList,List.length_cons,List.length_append,Nat.mul_add,Nat.add_mul,
        Nat.mul_one,Nat.add_assoc]
      omega

private def unaryAction : Bool → DRoutine k (Option Unit)
  | true => pure none
  | false => pure (some ())

def nat (s d : Fin k) (ne : s ≠ d) : Scanner s d unary where
  code := loop (bind (flag s d) unaryAction)
  rate := 4
  run := by
    intro n tail m hm
    induction n generalizing m with
    | zero => exact (Within.loop_done (Within.bind (f:=unaryAction) (flag_run s d ne false tail m hm)
        (within_pure _ _))).mono (by decide)
    | succ n ih =>
      let rest := unary n ++ tail
      have hf := flag_run s d ne true rest m hm
      have st := Within.bind (f:=unaryAction) hf (within_pure none (advance m s d rest [true]))
      have rec := ih (advance m s d rest [true]) (by simp [advance,rest,ne])
      have full := Within.loop_more st rec
      rw [advance_next _ ne] at full
      exact full.mono (by simp [BoardBit.unary_length]; omega)

def key (s d : Fin k) (ne : s ≠ d) : Scanner s d encodeKey :=
  (cat ne (bit s d ne) (nat s d ne)).adapt id (by intro p; rfl)

theorem repeat_run {f : A → Bits} (p : Scanner s d f) (ne : s ≠ d)
    (xs : List A) (tail : Bits) (m : Mem k) (hm : m s = xs.flatMap f ++ tail) :
    (repeatN xs.length p.code).Within m
      (p.rate*((xs.flatMap f).length+xs.length)+1) ()
      (advance m s d tail (xs.flatMap f)) := by
  induction xs generalizing m with
  | nil =>
    simp only [List.flatMap_nil,List.nil_append] at hm
    simpa [advance,mset_self_eq m s hm,mset_self_eq,repeatN] using within_pure () m
  | cons x xs ih =>
    let rest := xs.flatMap f ++ tail
    have hd := p.run x rest m (by simpa [List.flatMap_cons,rest,List.append_assoc] using hm)
    have tl := ih (advance m s d rest (f x)) (by simp [advance,rest,ne])
    rw [advance_next _ ne] at tl
    exact (hd.seq tl).mono (by simp [Nat.mul_add]; omega)

private def diskBody (s d : Fin k) (ne : s ≠ d) (b c : Bool) : DRoutine k Unit :=
  repeatN (if b then 10 else if c then 6 else 2) (key s d ne).code

def disk (s d : Fin k) (ne : s ≠ d) : Scanner s d encodeDisk where
  code := bind (flag s d) (fun b => bind (flag s d) (diskBody s d ne b))
  rate := 180
  run := by
    rintro ⟨id,kind,pins,hsize⟩ tail m hm
    cases kind <;>
      (first | let b := false; let c := false; change pins.length = 2 at hsize
             | let b := false; let c := true; change pins.length = 6 at hsize
             | let b := true; let c := false; change pins.length = 10 at hsize)
    all_goals
      let body := pins.flatMap encodeKey
      have one := flag_run s d ne b (c::(body++tail)) m hm
      let u := advance m s d (c::(body++tail)) [b]
      have two := flag_run s d ne c (body++tail) u (by simp [u,advance,ne])
      let v := advance u s d (body++tail) [c]
      have copy := repeat_run (key s d ne) ne pins tail v (by simp [v,body,advance,ne])
      rw [hsize] at copy
      have phase : (diskBody s d ne b c).Within v _ () _ := copy
      have run := Within.bind (f:=fun b => bind (flag s d) (diskBody s d ne b)) one
        (Within.bind (f:=diskBody s d ne b) two phase)
      simp only [u,v] at run
      rw [advance_next _ ne,advance_next _ ne] at run
      apply run.mono
      simp [encodeDisk,encodeKind, key,cat,bit,nat,adapt,Nat.mul_add]
      omega

def scene (s d : Fin k) (ne : s ≠ d) : Scanner s d (fun x : Scene => encodeScene x.1 x.2) :=
  cat ne (list ne (list ne (nat s d ne))) (list ne (disk s d ne))

end Scanner
end DiceReduction.Plane.BitCompiler
