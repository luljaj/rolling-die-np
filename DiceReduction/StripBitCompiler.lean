import DiceReduction.StripBitCompilerScan

namespace DiceReduction.StripBit
open Cook Cook.Bit Cook.Bit.DRoutine Strip Encoding BoardBit

private def tag : Event → Kind
  | .birth _ => .birth | .death _ => .death | .switch _ => .switch
private def index : Event → Nat
  | .birth i | .death i | .switch i => i
@[simp] private theorem event_tag (e : Event) : (tag e).event (index e)=e := by cases e <;> rfl

private theorem record_event (e : Event) (b : Bool) (tail : Bits) :
    readRecord (encodeEvent e ++ b::tail) = ⟨tag e,index e,b,tail⟩ := by
  cases e <;> cases b <;> simp [readRecord,encodeEvent,tag,index,getKind]

private def atTag (es : List Event) : Bits := (encodeEvents es).tail
private theorem tag_eq (e : Event) (es : List Event) : atTag (e::es)=encodeEvent e ++ encodeEvents es := by
  simp [atTag,encodeEvents,List.append_assoc]
private theorem marker (e : Event) (es : List Event) : encodeEvents (e::es)=true :: atTag (e::es) := by
  rw [tag_eq]; simp [encodeEvents,List.append_assoc]

theorem scan_canonical (es : List Event) (v h : Nat) (le : v≤h) (gs : List Gate)
    (ok : lower (max (2*h) (peak (2*v) es)) (2*v) es = some gs) :
    let w := max (2*h) (peak (2*v) es)
    scan (atTag es) v h = (w/2,gs) ∧ 2*(w/2)=w := by
  dsimp only
  match es with
  | [] => simp [lower] at ok
  | [e] =>
    unfold lower at ok
    split at ok
    · rename_i eq
      simp at eq
      obtain ⟨hv,rfl⟩ := eq
      have hmax : max (2*h) (peak (2*v) [.death 0])=2*h := by simp [peak,after]; omega
      rw [hmax] at ok ⊢
      cases ok
      rw [scan.eq_1,tag_eq,show encodeEvents []=[false] from rfl,record_event]
      simp [finalGates]
    · contradiction
  | e::f::tl =>
    let vp := afterHalf v (tag e)
    let hp := max h vp
    let w := max (2*h) (peak (2*v) (e::f::tl))
    have hnext : after (2*v) e = 2*vp := by simpa [vp] using after_half (tag e) v (index e)
    have hwidth : max (2*hp) (peak (2*vp) (f::tl))=w := by
      have hg := peak_ge (2*vp) (f::tl)
      dsimp only [w,hp]; rw [show peak (2*v) (e::f::tl)=max (2*v) (peak (after (2*v) e) (f::tl)) from rfl,hnext]; omega
    cases hr : lower w (2*vp) (f::tl) with
    | none =>
      change lower w (2*v) (e::f::tl) = some gs at ok
      simp [lower,hnext,hr] at ok
    | some tail =>
      change lower w (2*v) (e::f::tl) = some gs at ok
      simp [lower,hnext,hr] at ok
      obtain ⟨_, rfl⟩ := ok
      have rec := scan_canonical (f::tl) vp hp (Nat.le_max_right ..) tail (hwidth ▸ hr)
      dsimp only at rec
      rw [hwidth] at rec
      rw [scan.eq_1,tag_eq,marker f tl,record_event]
      simp only [dite_true,event_tag]
      exact ⟨by change ((scan (atTag (f::tl)) vp hp).1, expand (2*v) e ++
                     (scan (atTag (f::tl)) vp hp).2) = (w/2,expand (2*v) e++tail)
                rw [rec.1],rec.2⟩
termination_by es.length

def output (bs : Bits) : Bits :=
  let result := scan bs.tail 0 3
  encodeProgram (2*result.1) result.2

theorem output_encodeEvents {es : List Event} {w : Nat} {gs : List Gate}
    (ok : Strip.compile es = some (w,gs)) : output (encodeEvents es)=encodeProgram w gs := by
  cases hl : lower (max 6 (peak 0 es)) 0 es with
  | none => simp [Strip.compile,hl] at ok
  | some tail =>
    simp [Strip.compile,hl] at ok
    obtain ⟨rfl,rfl⟩ := ok
    have rec := scan_canonical es 0 3 (by decide) tail hl
    change scan (atTag es) 0 3=(_,tail) ∧ _ at rec
    change encodeProgram (2*(scan (atTag es) 0 3).1) (scan (atTag es) 0 3).2=_
    rw [rec.1]; simp only [rec.2]

private theorem action_len (a : DAction k X) (m : Mem k) (i : Fin k) :
    ((a.exec m).2 i).length ≤ (m i).length+1 := by
  cases a <;> simp only [DAction.exec]
  · omega
  · rename_i j _ _
    by_cases e : i=j <;> simp [mset,e] <;> omega
  · rename_i j _
    by_cases e : i=j <;> simp [mset,e] <;> omega

private theorem run_len {P : DRoutine k R'} {q m t r last} (h : P.Runs q m t r last) (i : Fin k) :
    (last i).length ≤ (m i).length+t := by
  induction h with
  | @done q m out last he =>
    have h := action_len (P.op q) m i; rw [he] at h; exact h
  | @more q m p mid t out last he tail ih =>
    have h := action_len (P.op q) m i; rw [he] at h; dsimp only at h; omega

private theorem within_len {P : DRoutine k R'} {m b r last} (h : P.Within m b r last) (i : Fin k) :
    (last i).length ≤ (m i).length+b := by
  obtain ⟨t,ht,hr⟩ := h
  have := run_len hr i; omega

private def start : DRoutine K Unit :=
  DRoutine.seq (moveAll 11 0) (DRoutine.seq (Op.setConst width 6).code
    (DRoutine.seq (Op.setConst half 3).code (Op.popIn.code.bind (fun _ => DRoutine.pure ()))))

private theorem start_run (bs : Bits) :
    start.Within (initMem (11:Fin K) bs) (3*bs.length+20) () (store bs.tail [] 0 6 0 0 0 3).mem := by
  have h := within_moveAll (src:=(11:Fin K)) (dst:=0) (by decide) (initMem 11 bs)
  simp only [initMem_self,initMem_ne (show (0:Fin K)≠11 by decide),List.reverse_reverse,List.length_reverse,
    List.append_nil] at h
  have he : mset (mset (initMem 11 bs) 11 []) 0 bs = (store bs [] 0 0 0 0 0 0).mem := by
    funext ⟨j,hj⟩; match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
    | _+12 => unfold K at hj; omega
  rw [he] at h
  have w := (Op.setConst width 6).run (store bs [] 0 0 0 0 0 0)
  have v := (Op.setConst half 3).run (store bs [] 0 6 0 0 0 0)
  have p := Op.popIn.run (store bs [] 0 6 0 0 0 3)
  simp only [Op.setConst,put_width,put_half,val_width,val_half] at w v
  simp only [Op.popIn,in_store,read_store] at p
  exact (h.seq (w.seq (v.seq (Within.bind (f:=fun _ => DRoutine.pure ()) p (within_pure _ _))))).mono (by omega)

private def finish : DRoutine K Unit :=
  DRoutine.seq (push 1 false) (DRoutine.seq (moveAll 1 9)
    (DRoutine.seq (copyAll (cell width) 10 8) (DRoutine.seq (push 10 false) (moveAll 9 10))))

private theorem finish_run (s : Store) :
    ∃ m, finish.Within s.mem (6*s.output.length+7*s.val width+20) () m ∧
      (m 10).reverse=unary (s.val width) ++ s.output.reverse ++ [false] := by
  have p := within_push (1:Fin K) false s.mem
  let m1 := mset s.mem (1:Fin K) (false::s.output)
  have h := within_moveAll (src:=(1:Fin K)) (dst:=9) (by decide) m1
  have h19 : m1 9=[] := rfl
  rw [show m1 1=false::s.output from rfl,h19,List.append_nil] at h
  let m2 := mset (mset m1 (1:Fin K) []) 9 (false::s.output).reverse
  have hc := within_copyAll (src:=cell width) (dst:=10) (tmp:=8) (by decide) (by decide) (by decide) m2 (by rfl)
  have hw : m2 (cell width)=U (s.val width) := s.mem_reg width
  have h210 : m2 10=[] := rfl
  rw [hw,h210,List.append_nil,List.length_replicate] at hc
  let m3 := mset m2 (10:Fin K) (U (s.val width))
  have hp := within_push (10:Fin K) false m3
  let m4 := mset m3 (10:Fin K) (false::U (s.val width))
  have hm := within_moveAll (src:=(9:Fin K)) (dst:=10) (by decide) m4
  have h49 : m4 9=(false::s.output).reverse := rfl
  have h410 : m4 10=false::U (s.val width) := rfl
  rw [h49,h410,List.length_reverse,List.reverse_reverse] at hm
  refine ⟨_,(p.seq (h.seq (hc.seq (hp.seq hm)))).mono ?_,?_⟩
  · simp; omega
  · simp [unary,U,List.reverse_append,List.append_assoc]

def routine := start.seq (scanner.seq finish)

private def clock : Polynomial :=
  let n := Polynomial.input
  let B := Polynomial.add (.constant 6) (.mul (.constant 2) n)
  let block := Polynomial.add (.add (.mul (.add B (.constant 1)) (.add (.mul (.constant 21) B) (.constant 57)))
    (.mul (.constant 100) B)) (.constant 100)
  let cb := Polynomial.add (.add block (.mul (.constant 17) B)) (.constant 40)
  .add (.mul (.constant 14) (.mul (.add n (.constant 1)) cb)) (.add (.mul (.constant 3) n) (.constant 82))

/-- A deterministic polynomial-time one-tape transducer for the strip sweep.
    Its behavior on every successfully compiled event stream is exact. -/
def transduction : Complexity.Transduction output :=
  routine.toTransduction 11 10 output clock (by
    intro bs
    let B := 6+2*bs.length
    have ht : bs.tail.length ≤ bs.length := by simp
    obtain ⟨s,hs,ho,hw⟩ := scan_run bs.tail B 0 3 (by decide) (by dsimp [B]; omega) []
    let init := store bs.tail [] 0 6 0 0 0 3
    have hlen := within_len hs (1:Fin K)
    change s.output.length≤0+((bs.tail.length+1)*scanClock B) at hlen
    have hwlen := within_len hs (cell width)
    simp only [Store.mem_reg,List.length_replicate,val_width] at hwlen
    obtain ⟨m,hf,hm⟩ := finish_run s
    have hcomb := (start_run bs).seq (hs.seq hf)
    refine ⟨m,hcomb.mono ?_,?_⟩
    · let cost := (bs.length+1)*scanClock B
      have hle : (bs.tail.length+1)*scanClock B≤cost := Nat.mul_le_mul_right _ (by omega)
      have eq : clock.eval bs.length=14*cost+(3*bs.length+82) := by
        rfl
      rw [eq]; omega
    · rw [hm,ho,hw]; simp [output,encodeProgram,List.append_assoc])

end DiceReduction.StripBit
