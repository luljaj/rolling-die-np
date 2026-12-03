import DiceReduction.BoardBitProgramCheck
import DiceReduction.OneTapeComposition

namespace DiceReduction.BoardBit.ProgramMachine
open Cook Cook.Bit Cook.Bit.DRoutine Cook.Tape.Stacks Encoding Strip

abbrev ticks (n : Nat) : Bits := List.replicate n true
def Clean (m : Mem 12) : Prop := ∀ j : Fin 12, 4 ≤ j.val → m j = []

/-- Row routines preserve the program, counters and work stacks. Each row appends
its serialized digits to the reverse output stack. -/
structure Rows where
  header : DRoutine 12 Unit
  band : Bool → DRoutine 12 Unit
  bottom : DRoutine 12 Unit
  clock : Polynomial
  header_run (m : Mem 12) (w a : Nat) (hw : m 1 = ticks w) (ha : m 2 = ticks a)
      (clean : Clean m) : header.Within m (clock.eval (w+a+1)) ()
        (mset m 3 ((numbers (headerDigits w)).reverse ++ m 3))
  band_run (b : Bool) (m : Mem 12) (w a : Nat) (hw : m 1 = ticks w) (ha : m 2 = ticks a)
      (clean : Clean m) : (band b).Within m (clock.eval (w+a+1)) ()
        (mset m 3 ((numbers (bandDigits w (if b then .switch a else .rigid a))).reverse ++ m 3))
  bottom_run (m : Mem 12) (w a : Nat) (hw : m 1 = ticks w) (ha : m 2 = ticks a)
      (clean : Clean m) : bottom.Within m (clock.eval (w+a+1)) ()
        (mset m 3 ((numbers (bottomDigits w)).reverse ++ m 3))

private def mem (x : Bits) (w a : Nat) (out : Bits) : Mem 12 :=
  fun i => if i = 0 then x else if i = 1 then ticks w else if i = 2 then ticks a
    else if i = 3 then out else []

private theorem clean_mem (x : Bits) (w a : Nat) (out : Bits) : Clean (mem x w a out) := by
  intro j hj
  have ne (i : Fin 12) (hi : i.val < 4) : j ≠ i := by intro h; subst j; omega
  simp [mem, ne 0 (by decide), ne 1 (by decide), ne 2 (by decide), ne 3 (by decide)]

private theorem setInput (x : Bits) (w a : Nat) (o y : Bits) :
    mset (mem x w a o) 0 y = mem y w a o := by
  funext j; by_cases h : j = 0 <;> simp [mem, mset, h]
private theorem setWidth (x : Bits) (w a : Nat) (o : Bits) (v : Nat) :
    mset (mem x w a o) 1 (ticks v) = mem x v a o := by
  funext j; by_cases h : j = 1 <;> simp [mem, mset, h]
private theorem setAnchor (x : Bits) (w a : Nat) (o : Bits) (v : Nat) :
    mset (mem x w a o) 2 (ticks v) = mem x w v o := by
  funext j; by_cases h : j = 2 <;> simp [mem, mset, h]
private theorem setOutput (x : Bits) (w a : Nat) (o p : Bits) :
    mset (mem x w a o) 3 p = mem x w a p := by
  funext j; by_cases h : j = 3 <;> simp [mem, mset, h]

private def takeUnary (dst : Fin 12) : DRoutine 12 Unit := whileTrue 0 (push dst true)

private theorem take_run (dst : Fin 12) (ne : dst ≠ 0) (n : Nat) (rest : Bits) (m : Mem 12)
    (hx : m 0 = unary n ++ rest) :
    (takeUnary dst).Within m (3*n+2) () (mset (mset m 0 rest) dst (ticks n ++ m dst)) := by
  let f : Option Bool → DRoutine 12 (Option Unit) := fun
    | some true => seq (push dst true) (pure none)
    | _ => pure (some ())
  induction n generalizing m with
  | zero =>
    have st : (bind (pop 0) f).Within m 2 (some ()) (mset m 0 rest) :=
      Within.bind (f := f) (within_pop_cons 0 hx) (within_pure _ _)
    have eqm : mset (mset m 0 rest) dst (ticks 0 ++ m dst) = mset m 0 rest :=
      mset_self_eq _ _ (by simp [ne])
    rw [eqm]; exact Within.loop_done st
  | succ n ih =>
    let xs := unary n ++ rest
    let u := mset m 0 xs
    let v := mset u dst (true :: m dst)
    have hp : (pop 0).Within m 1 (some true) u := within_pop_cons 0 hx
    have add : (push dst true).Within u 1 () v := by simpa [v,u,ne] using within_push dst true u
    have st : (bind (pop 0) f).Within m 3 none v :=
      Within.bind (f := f) hp (add.seq (within_pure _ _))
    have rec := ih v (by simp [v,u,Ne.symm ne,xs])
    have rep : ticks n ++ true :: m dst = ticks (n+1) ++ m dst := by
      change ticks n ++ (ticks 1 ++ m dst) = ticks (n+1) ++ m dst
      rw [← List.append_assoc, List.replicate_append_replicate]
    have memEq : mset (mset v 0 rest) dst (ticks n ++ v dst) =
        mset (mset m 0 rest) dst (ticks (n+1) ++ m dst) := by
      simp only [v,mset_same,rep]
      rw [mset_comm _ ne, mset_mset_same]
      simp [u]
    rw [memEq] at rec
    exact (Within.loop_more st rec).mono (by omega)

private def kindAction (r : Rows) : Option Bool → DRoutine 12 (Option Unit)
  | none => pure (some ())
  | some b => seq (takeUnary 2) (seq (r.band b) (seq (clearStack 2) (pure none)))

private def gateAction (r : Rows) : Option Bool → DRoutine 12 (Option Unit)
  | some true => bind (pop 0) (kindAction r)
  | _ => seq r.bottom (pure (some ()))

private def gates (r : Rows) : DRoutine 12 Unit := loop (bind (pop 0) (gateAction r))

private def gateCost (r : Rows) (N : Nat) := 8*N+12+r.clock.eval (2*N+1)

private def gateOf (b : Bool) (a : Nat) : Gate := if b then .switch a else .rigid a

private theorem kind_run (r : Rows) (b : Bool) (w a : Nat) (xs out : Bits) :
    (kindAction r (some b)).Within (mem (unary a ++ xs) w 0 out)
      (3*a+2+r.clock.eval (w+a+1)+(3*a+2)+1) none
      (mem xs w 0 ((numbers (bandDigits w (gateOf b a))).reverse ++ out)) := by
  let u := mem (unary a ++ xs) w 0 out
  let v := mem xs w a out
  let o := (numbers (bandDigits w (gateOf b a))).reverse ++ out
  have read := take_run 2 (by decide) a xs u (by simp [u,mem])
  rw [show u 2 = [] from by simp [u,mem,ticks],List.append_nil] at read
  simp only [u,setInput,setAnchor] at read
  have band := r.band_run b v w a (by simp [v,mem]) (by simp [v,mem]) (clean_mem _ _ _ _)
  rw [show v 3 = out from by simp [v,mem]] at band
  change (r.band b).Within v _ () (mset (mem xs w a out) 3 o) at band
  rw [setOutput] at band
  have clear := within_clearStack 2 (mem xs w a o)
  rw [show (mem xs w a o) 2 = ticks a from by simp [mem],List.length_replicate] at clear
  change (clearStack 2).Within _ _ () (mset (mem xs w a o) 2 (ticks 0)) at clear
  rw [setAnchor] at clear
  exact (read.seq (band.seq (clear.seq (within_pure none _)))).mono (by omega)

private theorem gate_step (r : Rows) (b : Bool) (w a N : Nat) (xs out : Bits)
    (hw : w ≤ N) (ha : a ≤ N) :
    (bind (pop 0) (gateAction r)).Within (mem (true :: b :: (unary a ++ xs)) w 0 out)
      (gateCost r N) none (mem xs w 0 ((numbers (bandDigits w (gateOf b a))).reverse ++ out)) := by
  have marker := within_pop_cons (m := mem (true :: b :: (unary a ++ xs)) w 0 out) 0 rfl
  have kind := within_pop_cons (m := mem (b :: (unary a ++ xs)) w 0 out) 0 rfl
  rw [setInput] at marker kind
  have step := Within.bind (f := gateAction r) marker
    (Within.bind (f := kindAction r) kind (kind_run r b w a xs out))
  have clock := r.clock.eval_mono (show w+a+1 ≤ 2*N+1 by omega)
  exact step.mono (by unfold gateCost; omega)

private def printedGates (w : Nat) (gs : List Gate) := gs.flatMap fun g => numbers (bandDigits w g)

private theorem gates_run (r : Rows) (w N : Nat) (gs : List Gate) (out : Bits)
    (hw : w ≤ N) (hg : (encodeGates gs).length ≤ N) :
    (gates r).Within (mem (encodeGates gs ++ [false]) w 0 out)
      ((gs.length+1)*gateCost r N) ()
      (mem [] w 0 (((printedGates w gs ++ numbers (bottomDigits w)).reverse) ++ out)) := by
  induction gs generalizing out with
  | nil =>
    have marker := within_pop_cons (m := mem [false] w 0 out) 0 rfl
    rw [setInput] at marker
    have bottom := r.bottom_run (mem [] w 0 out) w 0 (by simp [mem]) (by simp [mem]) (clean_mem _ _ _ _)
    rw [show (mem [] w 0 out) 3 = out from by simp [mem],setOutput] at bottom
    have step := Within.loop_done (Within.bind (f := gateAction r) marker
      (bottom.seq (within_pure (some ()) _)))
    have clock := r.clock.eval_mono (show w+1 ≤ 2*N+1 by omega)
    exact step.mono (by simp [gateCost]; omega)
  | cons g gs ih =>
    cases g with
    | rigid a | switch a =>
      simp only [encodeGates_cons,encodeGate,List.cons_append,List.length_cons,List.length_append,
        unary_length] at hg
      have ha : a ≤ N := by omega
      have hr : (encodeGates gs).length ≤ N := by omega
      first
      | have step := gate_step r false w a N (encodeGates gs ++ [false]) out hw ha
        have run := Within.loop_more step (ih _ hr)
        simpa [gates, gateOf, printedGates, encodeGate, List.append_assoc, Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run
      | have step := gate_step r true w a N (encodeGates gs ++ [false]) out hw ha
        have run := Within.loop_more step (ih _ hr)
        simpa [gates, gateOf, printedGates, encodeGate, List.append_assoc, Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run

private def render (r : Rows) : DRoutine 12 Unit :=
  seq (takeUnary 3) (seq (push 3 false) (seq (takeUnary 1)
    (seq (copyAll 1 3 4) (seq (push 3 false) (seq r.header (gates r))))))

def outputWord (h w : Nat) (gs : List Gate) : Bits :=
  unary h ++ unary w ++ numbers (headerDigits w) ++ printedGates w gs ++ numbers (bottomDigits w)

private theorem render_run (r : Rows) (h w : Nat) (gs : List Gate) (N : Nat)
    (hh : h ≤ N) (hw : w ≤ N) (hg : (encodeGates gs).length ≤ N) :
    (render r).Within (mem (unary h ++ encodeProgram w gs) 0 0 [])
      (13*N+16 + (gs.length+2)*gateCost r N) () (mem [] w 0 (outputWord h w gs).reverse) := by
  let prog := encodeProgram w gs
  let tail := encodeGates gs ++ [false]
  let u := mem (unary h ++ prog) 0 0 []
  have height := take_run 3 (by decide) h prog u rfl
  simp only [u,setInput,show (mem (unary h ++ prog) 0 0 []) 3 = [] from rfl,
    List.append_nil,setOutput] at height
  have hEnd := within_push 3 false (mem prog 0 0 (ticks h))
  simp only [show (mem prog 0 0 (ticks h)) 3 = ticks h from rfl,setOutput] at hEnd
  let o1 := false :: ticks h
  have width := take_run 1 (by decide) w tail (mem prog 0 0 o1) (by simp [prog,tail,encodeProgram,mem,List.append_assoc])
  simp only [setInput,show (mem prog 0 0 o1) 1 = [] from rfl,List.append_nil,setWidth] at width
  have copy := within_copyAll (src := (1 : Fin 12)) (dst := 3) (tmp := 4) (by decide) (by decide)
    (by decide) (mem tail w 0 o1) rfl
  rw [show (mem tail w 0 o1) 1 = ticks w from rfl, show (mem tail w 0 o1) 3 = o1 from rfl,
    List.length_replicate,setOutput] at copy
  have wEnd := within_push 3 false (mem tail w 0 (ticks w ++ o1))
  rw [show (mem tail w 0 (ticks w ++ o1)) 3 = ticks w ++ o1 from rfl,setOutput] at wEnd
  let o2 := false :: (ticks w ++ o1)
  have hd := r.header_run (mem tail w 0 o2) w 0 rfl rfl (clean_mem _ _ _ _)
  rw [show (mem tail w 0 o2) 3 = o2 from rfl, setOutput] at hd
  have bands := gates_run r w N gs ((numbers (headerDigits w)).reverse ++ o2) hw hg
  have all := height.seq (hEnd.seq (width.seq (copy.seq (wEnd.seq (hd.seq bands)))))
  have clock := r.clock.eval_mono (show w+0+1 ≤ 2*N+1 by omega)
  have bound : 3*h+2+(1+(3*w+2+(7*w+4+(1+(r.clock.eval (w+0+1)+(gs.length+1)*gateCost r N)))))
      ≤ 13*N+16+(gs.length+2)*gateCost r N := by
    rw [Nat.succ_mul (gs.length+1)]
    unfold gateCost
    omega
  simpa only [render,outputWord,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_replicate,unary,List.append_assoc,List.singleton_append, o2,o1,ticks] using all.mono bound

private def dispatch (r : Rows) (ok : Bool) : DRoutine 12 Unit :=
  if ok then render r else pure ()

def program (r : Rows) : DRoutine 12 Unit :=
  seq (moveAll 4 0) (seq (copyAll 0 4 5) (bind check (dispatch r)))

private def gateLen_le (gs : List Gate) : gs.length ≤ (encodeGates gs).length := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    simp only [List.length_cons,encodeGates_cons,List.length_append,List.length_cons]
    omega

def countedOutput (x : Bits) : Bits :=
  match readUnary x with
  | none => []
  | some (h,p) => match decodeProgram p with
    | none => []
    | some (w,gs) => outputWord h w gs

theorem countedOutput_good (h w : Nat) (gs : List Gate) (hw : 0 < w) :
    countedOutput (unary h ++ encodeProgram w gs) = outputWord h w gs := by
  simp [countedOutput,decodeProgram_encodeProgram hw]

private theorem countedOutput_bad (x : Bits) (bad : x.foldl next .height ≠ .finished) : countedOutput x = [] := by
  unfold countedOutput
  cases hx : readUnary x with
  | none => rfl
  | some result =>
    obtain ⟨h,p⟩ := result
    cases hp : decodeProgram p with
    | none => simp [hp]
    | some result =>
      obtain ⟨w,gs⟩ := result
      obtain ⟨hw,rfl⟩ := decodeProgram_sound hp
      exact (bad ((readUnary_sound hx) ▸ check_complete h w gs hw)).elim

private def stackClock (r : Rows) : Polynomial :=
  let gates := Polynomial.add (.add (.mul (.constant 8) .input) (.constant 12))
    (r.clock.comp (.add (.mul (.constant 2) .input) (.constant 1)))
  .add (.add (.mul (.constant 25) .input) (.constant 30)) (.mul (.add .input (.constant 2)) gates)

def countedTransduction (r : Rows) : Complexity.Transduction countedOutput :=
  (program r).toTransduction 4 3 countedOutput (stackClock r) (by
    intro x
    let N := x.length
    let m := initMem (4 : Fin 12) x
    have move := within_moveAll (src := (4 : Fin 12)) (dst := 0) (by decide) m
    rw [show m 4 = x.reverse from rfl,show m 0 = [] from rfl,List.reverse_reverse,
      List.append_nil,List.length_reverse] at move
    have start : mset (mset m 4 []) 0 x = mem x 0 0 [] := by
      funext j
      by_cases h : j = 0 <;> by_cases h4 : j = 4 <;> simp [m,mset,mem,initMem,h,h4,ticks]
    rw [start] at move
    let u := mem x 0 0 []
    have copy := within_copyAll (src := (0 : Fin 12)) (dst := 4) (tmp := 5) (by decide)
      (by decide) (by decide) u rfl
    rw [show u 0 = x from rfl,show u 4 = [] from rfl,List.append_nil] at copy
    have inspect := within_check x (mset u 4 x) (by simp)
    rw [mset_mset_same,mset_self_eq u 4 (show u 4 = [] from rfl)] at inspect
    by_cases ok : x.foldl next .height = .finished
    · simp only [ok,decide_true] at inspect
      obtain ⟨h,w,gs,hw,hx⟩ := check_sound x ok
      have size : h + w + (encodeGates gs).length + 3 = N := by
        simp [N,hx,encodeProgram,List.length_append,unary_length]; omega
      have good := render_run r h w gs N (by omega) (by omega) (by omega)
      rw [← hx] at good
      have all := move.seq (copy.seq (Within.bind (f:=dispatch r) inspect good))
      refine ⟨_, all.mono ?_, ?_⟩
      · simp only [stackClock, Polynomial.eval, Polynomial.eval_comp]
        change 3*N+2 + (7*N+4 + (2*N+2 + (13*N+16+(gs.length+2)*gateCost r N))) ≤
          25*N+30+(N+2)*gateCost r N
        have more := Nat.mul_le_mul_right (gateCost r N)
          (show gs.length + 2 ≤ N + 2 from by have := gateLen_le gs; omega)
        omega
      · rw [hx,countedOutput_good _ _ _ hw]
        simp [mem]
    · simp only [decide_eq_false ok] at inspect
      have stop : (dispatch r false).Within u 1 () u := within_pure () u
      have all := move.seq (copy.seq (Within.bind (f:=dispatch r) inspect stop))
      refine ⟨u,all.mono ?_, ?_⟩
      · simp only [stackClock,Polynomial.eval,Polynomial.eval_comp]
        omega
      · rw [countedOutput_bad x ok]; rfl)

theorem countedOutput_height (x : Bits) : countedOutput (prependHeight x) = boardPrintBits x := by
  cases hp : decodeProgram x with
  | none =>
    obtain ⟨h,hx⟩ := prependHeight_suffix x
    simp [hx,countedOutput,boardPrintBits,hp]
  | some result =>
    obtain ⟨w,gs⟩ := result
    obtain ⟨hw,rfl⟩ := decodeProgram_sound hp
    rw [prependHeight_encode,countedOutput_good _ _ _ hw,boardPrintBits_encodeProgram hw,render_input_eq]
    rfl

/-- A polynomial-clocked one-tape printer on all bit strings, including malformed programs. -/
def boardTransduction (r : Rows) : Complexity.Transduction boardPrintBits :=
  (funext countedOutput_height) ▸ heightTransduction.seq (countedTransduction r)

end DiceReduction.BoardBit.ProgramMachine
