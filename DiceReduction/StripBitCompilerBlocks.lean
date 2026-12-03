import DiceReduction.StripBitCompilerRegisters

namespace DiceReduction.StripBit
open Cook Cook.Bit Strip Encoding BoardBit

abbrev active : R := ⟨0,by decide⟩
abbrev width : R := ⟨1,by decide⟩
abbrev idx : R := ⟨2,by decide⟩
abbrev count : R := ⟨3,by decide⟩
abbrev pos : R := ⟨4,by decide⟩
abbrev half : R := ⟨5,by decide⟩

def store (x o : Bits) (a w i n p h : Nat) : Store :=
  ⟨x,o, fun j => match j.val with | 0 => a | 1 => w | 2 => i | 3 => n | 4 => p | _ => h⟩

@[simp] theorem val_active : (store x o a w i n p h).val active = a := rfl
@[simp] theorem put_active : (store x o a w i n p h).put active z = store x o z w i n p h := by
  unfold Store.put store
  congr 1; funext ⟨j,hj⟩; match j with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | _+6 => omega
@[simp] theorem val_width : (store x o a w i n p h).val width = w := rfl
@[simp] theorem put_width : (store x o a w i n p h).put width z = store x o a z i n p h := by
  unfold Store.put store
  congr 1; funext ⟨j,hj⟩; match j with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | _+6 => omega
@[simp] theorem val_idx : (store x o a w i n p h).val idx = i := rfl
@[simp] theorem put_idx : (store x o a w i n p h).put idx z = store x o a w z n p h := by
  unfold Store.put store
  congr 1; funext ⟨j,hj⟩; match j with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | _+6 => omega
@[simp] theorem val_count : (store x o a w i n p h).val count = n := rfl
@[simp] theorem put_count : (store x o a w i n p h).put count z = store x o a w i z p h := by
  unfold Store.put store
  congr 1; funext ⟨j,hj⟩; match j with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | _+6 => omega
@[simp] theorem val_pos : (store x o a w i n p h).val pos = p := rfl
@[simp] theorem put_pos : (store x o a w i n p h).put pos z = store x o a w i n z h := by
  unfold Store.put store
  congr 1; funext ⟨j,hj⟩; match j with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | _+6 => omega
@[simp] theorem val_half : (store x o a w i n p h).val half = h := rfl
@[simp] theorem put_half : (store x o a w i n p h).put half z = store x o a w i n p z := by
  unfold Store.put store
  congr 1; funext ⟨j,hj⟩; match j with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | _+6 => omega
@[simp] theorem out_store : (store x o a w i n p h).output=o := rfl
@[simp] theorem in_store : (store x o a w i n p h).input=x := rfl
@[simp] theorem emit_store : (store x o a w i n p h).emit bs = store x (bs.reverse ++ o) a w i n p h := rfl
@[simp] theorem read_store : (store x o a w i n p h).read bs = store bs o a w i n p h := rfl

@[local simp] private theorem val0 : (store x o a w i n p h).val (0:R)=a := rfl
@[local simp] private theorem val1 : (store x o a w i n p h).val (1:R)=w := rfl
@[local simp] private theorem put0 : (store x o a w i n p h).put (0:R) z=store x o z w i n p h := put_active
@[local simp] private theorem put1 : (store x o a w i n p h).put (1:R) z=store x o a z i n p h := put_width

inductive Step | down | up | twice
def Step.atIndex : Step → Nat → Nat → Nat
  | .down, v, n => v-n
  | .up, v, n => v+n
  | .twice, v, n => v+2*n
def Step.inc (d : Step) (v : Nat) := d.atIndex v 1

@[simp] theorem Step.at_zero (d : Step) (p : Nat) : d.atIndex p 0=p := by cases d <;> simp [Step.atIndex]
theorem Step.at_next (d : Step) (p j : Nat) : d.atIndex p (j+1)=d.atIndex (d.inc p) j := by
  cases d <;> simp [Step.atIndex,Step.inc] <;> omega

def rigidSpan (d : Step) (n p : Nat) : List Gate := (List.range n).map fun j => .rigid (d.atIndex p j)
@[simp] theorem span_zero (d : Step) (p : Nat) : rigidSpan d 0 p=[] := rfl
theorem span_succ (d : Step) (n p : Nat) : rigidSpan d (n+1) p=.rigid p :: rigidSpan d n (d.inc p) := by
  rw [rigidSpan,List.range_succ_eq_map]
  simp [rigidSpan,List.map_map,Step.at_next,Function.comp_def]

def gate (b : Bool) (r : R) : Op Unit :=
  (Op.word [true,b]).seq ((Op.ones r).seq (Op.word [false]))

def gateWord (b : Bool) (n : Nat) : Bits := true :: b :: unary n

private theorem gate_eval (b : Bool) (r : R) (s : Store) :
    (gate b r).eval s=((),s.emit (gateWord b (s.val r))) := by
  simp [gate,Op.seq,Op.bind,Op.word,Op.ones,Store.emit,gateWord,unary,List.reverse_append,List.append_assoc]
private theorem gate_cost (b : Bool) (r : R) (s : Store) :
    (gate b r).cost s=7*s.val r+9 := by simp [gate,Op.seq,Op.bind,Op.word,Op.ones,Store.emit]; omega

def advance : Step → Op Unit
  | .down => (Op.dec pos).bind (fun _ => Op.pure ())
  | .up => Op.inc pos
  | .twice => (Op.inc pos).seq (Op.inc pos)

private theorem adv_eval (d : Step) (x o : Bits) (a w i n p h : Nat) :
    (advance d).eval (store x o a w i n p h) = ((),store x o a w i n (d.inc p) h) := by
  cases d <;> simp [advance,Op.dec,Op.bind,Op.pure,Op.inc,Op.seq,Step.inc,Step.atIndex] <;> rfl
private theorem adv_cost (d : Step) (s : Store) : (advance d).cost s≤3 := by
  cases d <;> simp [advance,Op.dec,Op.bind,Op.pure,Op.inc,Op.seq]

def gateStep (d : Step) := (gate false pos).seq (advance d)
private theorem stepPres (d : Step) (s : Store) : ((gateStep d).eval s).2.val count=s.val count := by
  cases d <;> simp [gateStep,Op.seq,Op.bind,gate_eval,advance,Op.dec,Op.pure,Op.inc,Store.put,Store.emit,setR]
  all_goals rfl
def span (d : Step) : Op Unit := Op.counted count (gateStep d) (stepPres d)

theorem span_spec (d : Step) (B n p : Nat) (hl : p+2*n≤B) (x o : Bits) (a w i h : Nat) :
    (span d).eval (store x o a w i n p h) = ((),store x ((encodeGates (rigidSpan d n p)).reverse++o)
      a w i 0 (d.atIndex p n) h) ∧
    (span d).cost (store x o a w i n p h) ≤ n*(7*B+15)+3 := by
  induction n generalizing p o with
  | zero =>
    have hz := Op.counted_zero count (gateStep d) (stepPres d) (store x o a w i 0 p h) rfl
    simpa [span] using And.intro hz.1 (Nat.le_of_eq hz.2)
  | succ n ih =>
    let s := store x o a w i (n+1) p h
    have hn := Op.counted_succ count (gateStep d) (stepPres d) s (Nat.succ_pos n)
    let o' := (gateWord false p).reverse++o
    let m := store x o' a w i n (d.inc p) h
    have hp : s.put count (s.val count-1) = store x o a w i n p h := by simp [s]
    have he : ((gateStep d).eval (store x o a w i n p h)).2=m := by
      simp [m,o',gateStep,Op.seq,Op.bind,gate_eval,adv_eval]
    have hcost : (gateStep d).cost (store x o a w i n p h) ≤ 7*p+12 := by
      have hc := adv_cost d ((gate false pos).eval (store x o a w i n p h)).2
      simp only [gateStep,Op.seq,Op.bind,gate_cost,val_pos]; omega
    simp only [hp,he] at hn
    have le : d.inc p+2*n≤B := by cases d <;> simp [Step.inc,Step.atIndex] <;> omega
    obtain ⟨er,cr⟩ := ih (d.inc p) le o'
    constructor
    · rw [show (span d).eval s=(span d).eval m from hn.1,er,span_succ]
      simp [o',Step.at_next,gateWord,encodeGate,List.reverse_append,List.append_assoc]
    · change (span d).cost s ≤ _
      rw [show (span d).cost s=(gateStep d).cost (store x o a w i n p h)+3+(span d).cost m from hn.2]
      change (span d).cost m ≤ _ at cr
      rw [Nat.succ_mul]; omega


inductive Kind | birth | death | switch deriving DecidableEq

def Kind.event : Kind → Nat → Event
  | .birth, i => .birth i
  | .death, i => .death i
  | .switch, i => .switch i

def dec1 (r : R) := (Op.dec r).bind fun _ => Op.pure ()
def birthSetup := (Op.add active count (by decide)).seq ((Op.sub count idx).seq
  ((Op.add active pos (by decide)).seq (dec1 pos)))
def deathSetup := (Op.add active count (by decide)).seq ((Op.sub count idx).seq
  ((dec1 count).seq ((dec1 count).seq ((Op.inc count).seq (Op.add idx pos (by decide))))))
def bottomSetup := (Op.add half count (by decide)).seq ((dec1 count).seq (Op.inc pos))

private theorem up_seq (n p : Nat) :
    rigidSpan .up (n+1) p = .rigid p :: (List.range n).map (fun j => .rigid (p+1+j)) := by
  rw [span_succ]; rfl

def block : Kind → Op Unit
  | .birth => birthSetup.seq ((span .down).seq (Op.clear pos))
  | .death => deathSetup.seq ((span .up).seq (Op.clear pos))
  | .switch => gate true idx

def blockClock (B : Nat) := (B+1)*(21*B+57)+100*B+100

theorem block_spec (kind : Kind) (B a w i h : Nat) (ha : a≤B) (hi : i≤B) (x o : Bits) :
    (block kind).eval (store x o a w i 0 0 h) =
      ((),store x ((encodeGates (expand a (kind.event i))).reverse++o) a w i 0 0 h) ∧
    (block kind).cost (store x o a w i 0 0 h) ≤ blockClock B := by
  cases kind with
  | birth =>
    have hs := span_spec .down (3*B+6) (a-i) (a-1) (by omega) x o a w i h
    have hg : rigidSpan .down (a-i) (a-1) = expand a (.birth i) := rfl
    rw [hg] at hs
    have hm := Nat.mul_le_mul_right (21*B+57) (show a-i ≤ B+1 by omega)
    have hclock : 7*(3*B+6)+15=21*B+57 := by omega
    rw [hclock] at hs
    simp [block,birthSetup,Op.seq,Op.bind,Op.add,Op.sub,dec1,Op.dec,Op.pure,Op.clear,hs.1,
      Step.atIndex,Kind.event,blockClock]
    omega
  | death =>
    have hs := span_spec .up (3*B+6) (a-(i+2)+1) i (by omega) x o a w i h
    have hg : rigidSpan .up (a-(i+2)+1) i = expand a (.death i) := up_seq .. 
    rw [hg] at hs
    have hm := Nat.mul_le_mul_right (21*B+57) (show a-(i+2)+1 ≤ B+1 by omega)
    have hclock : 7*(3*B+6)+15=21*B+57 := by omega
    rw [hclock] at hs
    have he : a-i-1-1=a-(i+2) := by omega
    simp [block,deathSetup,Op.seq,Op.bind,Op.add,Op.sub,dec1,Op.dec,Op.inc,Op.pure,Op.clear,
      he,hs.1,Step.atIndex,Kind.event,blockClock]; omega
  | switch =>
    simp [block,gate_eval,gate_cost,Kind.event,expand,gateWord,encodeGate,blockClock]; omega

def finalGates (h : Nat) : List Gate := (List.range (h-1)).map fun j => .rigid (2*j+1)
def bottom := bottomSetup.seq ((span .twice).seq (Op.clear pos))
theorem bottom_spec (B a w i h : Nat) (hh : h≤B) (x o : Bits) :
    bottom.eval (store x o a w i 0 0 h) =
      ((),store x ((encodeGates (finalGates h)).reverse++o) a w i 0 0 h) ∧
    bottom.cost (store x o a w i 0 0 h) ≤ blockClock B := by
  have hs := span_spec .twice (3*B+6) (h-1) 1 (by omega) x o a w i h
  have hg : rigidSpan .twice (h-1) 1= finalGates h := by
    simp [rigidSpan,finalGates,Step.atIndex,Nat.add_comm]
  rw [hg] at hs
  have hm := Nat.mul_le_mul_right (21*B+57) (show h-1 ≤ B+1 by omega)
  have hclock : 7*(3*B+6)+15=21*B+57 := by omega
  rw [hclock] at hs
  simp [bottom,bottomSetup,Op.seq,Op.bind,Op.add,dec1,Op.dec,Op.pure,Op.inc,Op.clear,
    hs.1,Step.atIndex,blockClock]; omega

def bump := (Op.inc active).seq (Op.inc active)
def widen := (Op.inc width).seq ((Op.inc width).seq (Op.inc half))
def update : Kind → Op Unit
  | .birth => (Op.equal active width (by decide)).bind (fun eq => (if eq then widen else Op.pure ()).seq bump)
  | .death => (dec1 active).seq (dec1 active)
  | .switch => Op.pure ()

theorem update_spec (k : Kind) (B v h i : Nat) (le : v≤h) (hb : 2*h≤B) (x o : Bits) :
    let a := 2*v
    let w := 2*h
    let next := after a (k.event i)
    let newWidth := max w next
    (update k).eval (store x o a w i 0 0 h) =
      ((),store x o next newWidth i 0 0 (newWidth/2)) ∧
    (update k).cost (store x o a w i 0 0 h) ≤ 11*B+20 := by
  dsimp only
  cases k with
  | birth =>
    by_cases e : 2*v=2*h
    · have he : v=h := by omega
      subst v
      simp [update,Op.equal,Op.bind,Op.seq,widen,bump,Op.inc,Kind.event,after]; omega
    · have lt : 2*v+2≤2*h := by omega
      simp [update,Op.equal,Op.bind,Op.seq,widen,bump,Op.inc,Op.pure,Kind.event,after,e,Nat.max_eq_left lt]
      omega
  | death =>
    have lt : 2*v-2≤2*h := by omega
    simp [update,dec1,Op.bind,Op.seq,Op.dec,Op.pure,Kind.event,after,Nat.max_eq_left lt]
    congr 1
  | switch =>
    have lt : 2*v≤2*h := by omega
    simp [update,Op.pure,Kind.event,after,Nat.max_eq_left lt]

def ordinary (k : Kind) := (block k).seq ((update k).seq (Op.clear idx))

theorem ordinary_spec (k : Kind) (B v h i : Nat) (le : v≤h) (hb : 2*h≤B) (hi : i≤B) (x o : Bits) :
    let a := 2*v
    let w := 2*h
    let next := after a (k.event i)
    let newWidth := max w next
    (ordinary k).eval (store x o a w i 0 0 h) =
      ((),store x ((encodeGates (expand a (k.event i))).reverse++o) next newWidth 0 0 0 (newWidth/2)) ∧
    (ordinary k).cost (store x o a w i 0 0 h) ≤ blockClock B+14*B+22 := by
  dsimp only
  have a := block_spec k B (2*v) (2*h) i h (by omega) hi x o
  have b := update_spec k B v h i le hb x ((encodeGates (expand (2*v) (k.event i))).reverse++o)
  dsimp only at b
  simp [ordinary,Op.seq,Op.bind,a.1,b.1,Op.clear]; omega

end DiceReduction.StripBit
