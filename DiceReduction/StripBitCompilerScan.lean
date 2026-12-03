import DiceReduction.StripBitCompilerBlocks
import DiceReduction.CookBitEncoding

namespace DiceReduction.StripBit
open Cook Cook.Bit Cook.Bit.DRoutine Strip Encoding BoardBit
open Cook.Tape.Stacks (Listed)

instance : Listed Kind := ⟨⟨[.birth,.death,.switch],fun k => by cases k <;> simp⟩⟩

private def unaryStep : Op (Option Unit) :=
  Op.popIn.bind fun b => if b=some true then (Op.inc idx).seq (Op.pure none) else Op.pure (some ())

private theorem unary_lt (s : Store) (h : (unaryStep.eval s).1=none) :
    (unaryStep.eval s).2.input.length < s.input.length := by
  simp only [unaryStep,Op.bind,Op.popIn] at h ⊢
  split <;> rename_i e
  · simp [Op.seq,Op.bind,Op.inc,Op.pure,Store.put,Store.read]
    cases he : s.input <;> simp_all
  · simp [e,Op.pure] at h

private def readI := Op.looping unaryStep (fun s => s.input.length) unary_lt

private theorem readI_spec (x : Bits) (o : Bits) (a w i n p h : Nat) :
    let z := splitUnaryPrefix x
    readI.eval (store x o a w i n p h)=((),store z.2 o a w (i+z.1) n p h) ∧
    readI.cost (store x o a w i n p h) ≤ 3*x.length+2 := by
  dsimp only
  induction x generalizing i with
  | nil =>
    let s := store [] o a w i n p h
    have he : unaryStep.eval s=(some (),s) := rfl
    have hc := Op.looping_done unaryStep (fun s => s.input.length) unary_lt s (by rw [he])
    exact ⟨hc.1, Nat.le_of_eq hc.2⟩
  | cons b xs ih =>
    cases b with
    | false =>
      let s := store (false::xs) o a w i n p h
      have he : unaryStep.eval s=(some (),store xs o a w i n p h) := rfl
      have hc := Op.looping_done unaryStep (fun s => s.input.length) unary_lt s (by rw [he])
      refine ⟨hc.1,?_⟩
      change readI.cost s ≤ _
      rw [show readI.cost s=2 from hc.2]; simp
    | true =>
      let s := store (true::xs) o a w i n p h
      let t := store xs o a w (i+1) n p h
      have he : unaryStep.eval s=(none,t) := by simp [unaryStep,Op.seq,Op.bind,Op.popIn,Op.inc,Op.pure,s,t]
      have hc := Op.looping_more unaryStep (fun s => s.input.length) unary_lt s (by rw [he])
      rw [he] at hc
      obtain ⟨hr,ht⟩ := ih (i+1)
      constructor
      · rw [show readI.eval s=readI.eval t from hc.1,hr]
        simp [splitUnaryPrefix,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
      · rw [show readI.cost s=3+readI.cost t from hc.2]
        dsimp [t]; omega

def getKind (b c : Option Bool) : Kind :=
  if b=some true then .switch else if c=some true then .death else .birth

structure Record where
  kind : Kind
  index : Nat
  more : Bool
  rest : Bits

def readRecord (x : Bits) : Record :=
  let z := splitUnaryPrefix x.tail.tail
  ⟨getKind x.head? x.tail.head?,z.1,z.2.head? == some true,z.2.tail⟩

private def parse : Op (Kind × Bool) :=
  Op.popIn.bind fun b => Op.popIn.bind fun c => readI.seq
    (Op.popIn.bind fun t => Op.pure (getKind b c,t == some true))

private theorem parse_spec (x o : Bits) (a w h : Nat) :
    let r := readRecord x
    parse.eval (store x o a w 0 0 0 h) = ((r.kind,r.more),store r.rest o a w r.index 0 0 h) ∧
    parse.cost (store x o a w 0 0 0 h) ≤ 3*x.length+6 := by
  have h := readI_spec x.tail.tail o a w 0 0 0 h
  simp only [Nat.zero_add] at h
  simp [parse,Op.bind,Op.seq,Op.popIn,Op.pure,readRecord,h.1]
  simp at h; omega

theorem readRecord_bounds (x : Bits) :
    (readRecord x).index ≤ x.length ∧ (readRecord x).rest.length ≤ x.length ∧
      ((readRecord x).more=true → (readRecord x).rest.length < x.length) := by
  have hi := splitUnaryPrefix_fst_le x.tail.tail
  have hs := splitUnaryPrefix_snd_le x.tail.tail
  change _ ≤ _ ∧ (splitUnaryPrefix x.tail.tail).2.tail.length ≤ _ ∧ _
  simp [readRecord] at *
  constructor
  · omega
  · constructor
    · omega
    · intro h
      cases he : (splitUnaryPrefix x.tail.tail).2 with
      | nil => simp [he] at h
      | cons b xs => simp [he] at *; omega

def afterHalf (v : Nat) : Kind → Nat
  | .birth => v+1 | .death => v-1 | .switch => v
theorem after_half (k : Kind) (v i : Nat) :
    after (2*v) (k.event i)=2*afterHalf v k := by
  cases k <;> simp [after,Kind.event,afterHalf] <;> omega

private def tailAction (r : Kind × Bool) : Op (Option Unit) :=
  if r.2 then (ordinary r.1).seq (Op.pure none) else bottom.seq (Op.pure (some ()))

private def step := parse.bind tailAction
def scanner : DRoutine K Unit := loop step.code

/-- Total semantics from the first tag bit of an event. Missing bits and an
    early end of input lead to the finite bottom block. -/
def scan (x : Bits) (v h : Nat) : Nat × List Gate :=
  let r := readRecord x
  if hm : r.more then
    let next := afterHalf v r.kind
    let tail := scan r.rest next (max h next)
    (tail.1,expand (2*v) (r.kind.event r.index) ++ tail.2)
  else (h,finalGates h)
termination_by x.length
decreasing_by exact (readRecord_bounds x).2.2 hm

def scanClock (B : Nat) := blockClock B+17*B+40

theorem scan_run (x : Bits) (B v h : Nat) (hv : v≤h) (hb : 2*h+2*x.length≤B) (o : Bits) :
    ∃ last : Store, scanner.Within (store x o (2*v) (2*h) 0 0 0 h).mem
      ((x.length+1)*scanClock B) () last.mem ∧
      last.output = (encodeGates (scan x v h).2).reverse++o ∧ last.val width=2*(scan x v h).1 := by
  let r := readRecord x
  have hlen := (readRecord_bounds x).1
  have hip : r.index≤B := by dsimp [r]; omega
  have hparse := parse_spec x o (2*v) (2*h) h
  let s := store x o (2*v) (2*h) 0 0 0 h
  let m := store r.rest o (2*v) (2*h) r.index 0 0 h
  have hp : parse.code.Within s.mem (3*x.length+6) (r.kind,r.more) m.mem := by
    have run := parse.run s
    rw [hparse.1] at run
    exact run.mono hparse.2
  let k := r.kind
  cases hm : r.more with
  | false =>
    have b := bottom_spec B (2*v) (2*h) r.index h (by omega) r.rest o
    let final := store r.rest ((encodeGates (finalGates h)).reverse++o) (2*v) (2*h) r.index 0 0 h
    have hr := bottom.run m
    rw [b.1] at hr
    have st : step.code.Within s.mem ((3*x.length+6)+(blockClock B+1)) (some ()) final.mem := by
      rw [hm] at hp
      exact Within.bind (f:=fun v => (tailAction v).code) hp ((hr.mono b.2).seq (within_pure (some ()) _))
    refine ⟨final,(Within.loop_done st).mono ?_,?_⟩
    · have le := Nat.mul_le_mul_right (scanClock B) (show 1≤x.length+1 by omega)
      simp only [Nat.one_mul] at le
      unfold scanClock at *; omega
    · rw [scan.eq_1]; simp only [show (readRecord x).more=false from hm,Bool.false_eq_true,dite_false]
      exact ⟨rfl,rfl⟩
  | true =>
    let vp := afterHalf v k
    let hp' := max h vp
    let o' := (encodeGates (expand (2*v) (k.event r.index))).reverse++o
    have hwidth : max (2*h) (after (2*v) (k.event r.index)) = 2*hp' := by
      rw [after_half]; dsimp [hp',vp]; omega
    have hr := ordinary_spec k B v h r.index hv (by omega) hip r.rest o
    dsimp only at hr
    rw [hwidth,after_half] at hr
    simp only [Nat.mul_div_cancel_left _ (by decide : 0<2)] at hr
    let mid := store r.rest o' (2*vp) (2*hp') 0 0 0 hp'
    have run := (ordinary k).run m
    rw [hr.1] at run
    have st : step.code.Within s.mem ((3*x.length+6) + ((blockClock B+14*B+22)+1)) none mid.mem := by
      rw [hm] at hp
      exact Within.bind (f:=fun v => (tailAction v).code) hp ((run.mono hr.2).seq (within_pure none _))
    have hlt : r.rest.length < x.length := (readRecord_bounds x).2.2 hm
    have up : vp≤v+1 := by change afterHalf v k ≤ v+1; cases k <;> simp [afterHalf] <;> omega
    have hb' : 2*hp'+2*r.rest.length≤B := by dsimp [hp']; omega
    obtain ⟨last,hl,ho,hw⟩ := scan_run r.rest B vp hp' (Nat.le_max_right ..) hb' o'
    have hh := Within.loop_more st hl
    refine ⟨last,hh.mono ?_,?_⟩
    · have hm' := Nat.mul_le_mul_right (scanClock B) (show r.rest.length+1≤x.length by omega)
      rw [Nat.succ_mul x.length (scanClock B)]
      have hs : (3*x.length+6)+((blockClock B+14*B+22)+1)≤scanClock B := by unfold scanClock; omega
      omega
    · rw [scan.eq_1]; change _ ∧ _
      simp only [show (readRecord x).more=true from hm, dite_true, encodeGates_append,List.reverse_append,
        List.append_assoc]
      exact ⟨by simpa [r,vp,hp',k,o',List.append_assoc] using ho,hw⟩
termination_by x.length
decreasing_by exact (readRecord_bounds x).2.2 hm

end DiceReduction.StripBit
