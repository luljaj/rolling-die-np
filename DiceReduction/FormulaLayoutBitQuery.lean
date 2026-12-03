import DiceReduction.FormulaLayoutBitLoop

namespace DiceReduction.FormulaLayoutBit.Query
open Cook Cook.Bit Cook.Bit.DRoutine
open Cook.Complexity (Bits Transduction)
abbrev Env := Nat → Bits
def save (v : Env) (a : Nat) (bs : Bits) : Env := fun i => if i=a then bs else v i
abbrev ones (n : Nat) := List.replicate n true

/-- A bounded binary query. Binding a computed word exposes its reverse on
    a fresh stack, and enumeration binds the current index in unary. -/
inductive Expr
  | bits (bs : Bits)
  | cat (p q : Expr)
  | capture (key : Nat) (value body : Expr)
  | each (src index : Nat) (zero one : Expr)
  | equal (a b : Nat) (yes no : Expr)

def Expr.eval (v : Env) : Expr → Bits
  | .bits bs => bs
  | .cat p q => p.eval v ++ q.eval v
  | .capture key p q => q.eval (save v key (p.eval v).reverse)
  | .each src idx p q => enumerate 0 (fun i b => if b then q.eval (save v idx (ones i))
      else p.eval (save v idx (ones i))) (v src)
  | .equal a b p q => if (v a).length=(v b).length then p.eval v else q.eval v

def Expr.space : Expr → Nat
  | .bits _ => 0
  | .cat p q | .equal _ _ p q => max p.space q.space
  | .capture _ p q => 1+max p.space q.space
  | .each _ _ p q => 2+max p.space q.space

private abbrev K (k : Nat) := k+5
private def slot (k : Nat) (i : Fin 5) : Fin (K k) := ⟨i.val,by have := i.isLt; unfold K; omega⟩
@[local simp] private theorem slotval (k : Nat) (i : Fin 5) : (slot k i).val=i.val := rfl
@[local simp] private theorem lit3 : (3:Fin 5).val=3 := rfl
@[local simp] private theorem lit4 : (4:Fin 5).val=4 := rfl

private theorem lookup {k : Nat} (m : Mem k) (i j : Fin k) (v : Bits) :
    mset m i v j=if j.val=i.val then v else m j := by simp [mset,Fin.ext_iff]
attribute [local simp] lookup

private structure Ctx (W : PrintFrame E (K k)) (out : Fin (K k)) (n : Nat) where
  env : E → Env
  reg : Nat → Fin (K k)
  cap : Polynomial
  bound : ∀ e, W.valid e → ∀ r, (env e r).length≤cap.eval (W.size e)
  val : ∀ e, W.valid e → ∀ r, W.base e (reg r)=env e r
  lo : ∀ r, 2≤(reg r).val
  hi : ∀ r, (reg r).val<n
  dis : ∀ r, reg r ≠ out
  olo : 2≤out.val
  ohi : out.val<n
  tmp : ∀ e, W.valid e → ∀ j : Fin (K k), j.val<2 → W.base e j=[]
  fresh : ∀ e, W.valid e → ∀ j : Fin (K k), n≤j.val → W.base e j=[]

private def rangeRegs {W : PrintFrame E (K k)} (C : Ctx W out n) (s : Nat) (h : n+2≤K k) :
    RangeRegs (K k) out :=
  let i : Fin (K k) := ⟨n,by omega⟩
  let j : Fin (K k) := ⟨n+1,by omega⟩
  have lo := C.lo s
  have hi := C.hi s
  have ohi := C.ohi
  have olo := C.olo
  { src:=C.reg s,idx:=i,left:=j,tmp:=slot k 0,
    si:=fun eq => by have e:=congrArg Fin.val eq; change (C.reg s).val=n at e;omega
    sl:=fun eq => by have e:=congrArg Fin.val eq; change (C.reg s).val=n+1 at e;omega
    st:=fun eq => by have e:=congrArg Fin.val eq; change (C.reg s).val=0 at e;omega
    il:=fun eq => by have e:=congrArg Fin.val eq; change n=n+1 at e;omega
    it:=fun eq => by have e:=congrArg Fin.val eq; change n=0 at e;omega
    lt':=fun eq => by have e:=congrArg Fin.val eq; change n+1=0 at e;omega
    so:=C.dis s
    io:=fun eq => by have e:=congrArg Fin.val eq; change n=out.val at e;omega
    lo:=fun eq => by have e:=congrArg Fin.val eq; change n+1=out.val at e;omega
    to':=fun eq => by have e:=congrArg Fin.val eq; change 0=out.val at e;omega }

private def loopCtx {W : PrintFrame E (K k)} (C : Ctx W out n) (src idx : Nat) (h : n+2≤K k) :
    Ctx (loopFrame (rangeRegs C src h) W (fun e => C.env e src)) out (n+2) where
  env z := save (C.env z.1) idx (ones z.2.1)
  reg r := if r=idx then (rangeRegs C src h).idx else C.reg r
  cap := C.cap
  bound z hz r := by
    change (if r=idx then ones z.2.1 else C.env z.1 r).length≤C.cap.eval (W.size z.1)
    split
    · have hs : z.2.1+z.2.2.length+1=(C.env z.1 src).length := hz.2
      have := C.bound z.1 hz.1 src; simp; omega
    · exact C.bound _ hz.1 r
  val z hz r := by
    simp only [loopFrame,rangeRegs,lookup,save]
    by_cases he : r=idx
    · simp [he]
    · have := C.hi r
      simp [he,show (C.reg r).val≠n+1 by omega,show (C.reg r).val≠n by omega,C.val z.1 hz.1]
  lo r := by split <;> first | exact C.lo r | have := C.lo r; have := C.hi r; change 2≤n;omega
  hi r := by split <;> first | change n<n+2;omega | have := C.hi r;omega
  dis r := by split <;> first | exact C.dis r | exact (rangeRegs C src h).io
  olo := C.olo
  ohi := by have := C.ohi;omega
  tmp z hz j hj := by
    have := C.olo;have := C.ohi
    simp [loopFrame,rangeRegs,show j.val≠n by omega,show j.val≠n+1 by omega,C.tmp z.1 hz.1 j hj]
  fresh z hz j hj := by
    simp [loopFrame,rangeRegs,show j.val≠n by omega,show j.val≠n+1 by omega,C.fresh z.1 hz.1 j (by omega)]

private def outer (W : PrintFrame E k) (out : Fin k) : PrintFrame (E × Bits) k :=
  ⟨fun z => mset (W.base z.1) out z.2, fun z => W.size z.1, fun z => W.valid z.1⟩

private def freeReg (k n : Nat) (h : n+1≤K k) : Fin (K k) := ⟨n,by omega⟩

private def localCtx {W : PrintFrame E (K k)} (C : Ctx W out n) (h : n+1≤K k) :
    Ctx (outer W out) (freeReg k n h) (n+1) where
  env z := C.env z.1
  reg := C.reg
  cap := C.cap
  bound z h := C.bound z.1 h
  val z h r := by simp only [outer,mset_other _ (C.dis r)]; exact C.val z.1 h r
  lo := C.lo
  hi r := Nat.lt_trans (C.hi r) (Nat.lt_succ_self _)
  dis r := fun eq => by have e:=congrArg Fin.val eq;change (C.reg r).val=n at e;have := C.hi r;omega
  olo := by have := C.olo;have := C.ohi;change 2≤n;omega
  ohi := Nat.lt_succ_self _
  tmp z h j hj := by
    have := C.olo; simp [outer,show j.val≠out.val by omega,C.tmp z.1 h j hj]
  fresh z h j hj := by
    have := C.ohi;simp [outer,show j.val≠out.val by omega,C.fresh z.1 h j (by omega)]

private theorem action_length (a : DAction k X) (m : Mem k) (i : Fin k) :
    ((a.exec m).2 i).length≤(m i).length+1 := by
  cases a <;> simp only [DAction.exec]
  · omega
  · rename_i j _ _;by_cases e : i=j <;> simp [mset,e]
  · rename_i j _;by_cases e : i=j <;> simp [mset,e] <;> omega

private theorem run_length {P : DRoutine k R} {q m t a last} (h : P.Runs q m t a last) (i : Fin k) :
    (last i).length≤(m i).length+t := by
  induction h with
  | @done q m out last he => have h := action_length (P.op q) m i;rw [he] at h;exact h
  | @more q m p mid t out last he tail ih =>
    have h := action_length (P.op q) m i;rw [he] at h;dsimp only at h;omega

private theorem print_length {W : PrintFrame E k} {f : E→Bits} (p : Printer W out f) (e : E) (h : W.valid e) :
    (f e).length≤p.clock.eval (W.size e) := by
  obtain ⟨t,ht,hr⟩ := p.run e h []
  have hl := run_length hr out
  simp at hl;omega

private def saved (W : PrintFrame E k) (r : Fin k) (f : E→Bits) : PrintFrame E k :=
  ⟨fun e => mset (W.base e) r (f e).reverse,W.size,W.valid⟩

private def saveCtx {W : PrintFrame E (K k)} (C : Ctx W out n) (key : Nat) (h : n+1≤K k)
    (f : E→Bits) (p : Printer (outer W out) (freeReg k n h) (fun z => f z.1)) :
    Ctx (saved W (freeReg k n h) f) out (n+1) where
  env e := save (C.env e) key (f e).reverse
  reg r := if r=key then freeReg k n h else C.reg r
  cap := .add C.cap p.clock
  bound e he r := by
    change (if r=key then (f e).reverse else C.env e r).length≤C.cap.eval (W.size e)+p.clock.eval (W.size e)
    split
    · have h : (f e).length≤p.clock.eval (W.size e) := print_length p (e,[]) he
      simp;omega
    · have := C.bound e he r;omega
  val e he r := by
    simp only [saved,save,lookup];by_cases z : r=key
    · simp [z]
    · have := C.hi r;simp [z,freeReg,show (C.reg r).val≠n by omega,C.val e he]
  lo r := by split <;> first | exact C.lo r | have := C.olo;have := C.ohi;change 2≤n;omega
  hi r := by split <;> first | exact Nat.lt_succ_self _ | exact Nat.lt_trans (C.hi r) (Nat.lt_succ_self _)
  dis r := by split <;> first | exact C.dis r | intro eq;have e:=congrArg Fin.val eq;change n=out.val at e;have := C.ohi;omega
  olo := C.olo
  ohi := Nat.lt_trans C.ohi (Nat.lt_succ_self _)
  tmp e he j hj := by
    have := C.olo;have := C.ohi;simp [saved,freeReg,show j.val≠n by omega,C.tmp e he j hj]
  fresh e he j hj := by simp [saved,freeReg,show j.val≠n by omega,C.fresh e he j (by omega)]

private def bindPrinter {W : PrintFrame E (K k)} (C : Ctx W out n) (h : n+1≤K k)
    (f g : E→Bits) (p : Printer (outer W out) (freeReg k n h) (fun z => f z.1))
    (q : Printer (saved W (freeReg k n h) f) out g) : Printer W out g where
  code := seq p.code (seq q.code (clearStack (freeReg k n h)))
  clock := .add (.add (.mul (.constant 4) p.clock) q.clock) (.constant 2)
  run e he acc := by
    let r := freeReg k n h
    have dis : out≠r := fun h => by have e:=congrArg Fin.val h;change out.val=n at e;have := C.ohi;omega
    have hz : W.base e r=[] := C.fresh e he r (Nat.le_refl n)
    have hp := p.run (e,acc) he []
    change p.code.Within (mset (mset (W.base e) out acc) r []) _ ()
      (mset (mset (W.base e) out acc) r ((f e).reverse++[])) at hp
    simp only [List.append_nil,mset_comm _ dis,mset_self_eq _ r hz] at hp
    have hq := q.run e he acc
    let bs := (g e).reverse++acc
    let mid := mset (mset (W.base e) r (f e).reverse) out bs
    have clr := within_clearStack r mid
    have hlen : (mid r).length=(f e).length := by simp [mid,mset_other _ dis.symm]
    have eq : mset mid r []=mset (W.base e) out bs := by
      simp only [mid,mset_comm _ dis,mset_mset_same,mset_self_eq _ r hz]
    rw [hlen,eq] at clr
    have all := hp.seq (hq.seq clr)
    have hl : (f e).length≤p.clock.eval (W.size e) := print_length p (e,[]) he
    exact all.mono (by change p.clock.eval (W.size e)+(q.clock.eval (W.size e)+(3*(f e).length+2))≤_; simp [Polynomial.eval];omega)

private def test {W : PrintFrame E (K k)} (C : Ctx W out n) (a b : Nat) {f g : E→Bits}
    (p : Printer W out f) (q : Printer W out g) :
    Printer W out (fun e => if (C.env e a).length=(C.env e b).length then f e else g e) := by
  by_cases alias : C.reg a=C.reg b
  · apply p.congr;intro e he
    have ha := C.val e he a;rw [alias,C.val e he b] at ha;simp [ha]
  · let c := eqLen (C.reg a) (C.reg b) (slot k 0) (slot k 1)
    let next : Bool → DRoutine (K k) Unit := fun b => if b then p.code else q.code
    refine ⟨bind c next,.add (.add (.mul (.constant 11) C.cap) (.constant 11)) (.add p.clock q.clock), ?_⟩
    intro e he acc
    let m := mset (W.base e) out acc
    have hreg (r : Nat) : m (C.reg r)=C.env e r := by
      simp only [m,mset_other _ (C.dis r),C.val e he]
    have tmp (i : Fin 5) (hi : i.val<2) : m (slot k i)=[] := by
      have := C.olo; simp [m,show i.val≠out.val by omega,C.tmp e he (slot k i) hi]
    have diff (r : Nat) (i : Fin 5) (hi : i.val<2) : C.reg r≠slot k i := by
      intro eq;have h := congrArg Fin.val eq;change (C.reg r).val=i.val at h;have := C.lo r;omega
    have hc := within_eqLen alias (diff a 0 (by decide)) (diff a 1 (by decide)) (diff b 0 (by decide))
      (diff b 1 (by decide)) (show slot k 0≠slot k 1 by intro h; have := congrArg Fin.val h; simp at this)
      m (tmp 0 (by decide)) (tmp 1 (by decide))
    simp only [hreg] at hc
    have hb := C.bound e he a
    by_cases h : (C.env e a).length=(C.env e b).length
    · simp only [h,decide_true,if_true] at hc ⊢
      exact (Within.bind (f:=next) hc (p.run e he acc)).mono (by simp [Polynomial.eval];omega)
    · simp only [h,decide_false,if_false] at hc ⊢
      exact (Within.bind (f:=next) hc (q.run e he acc)).mono (by simp [Polynomial.eval];omega)

private def compiler : (p : Expr) → {E : Type} → {k n : Nat} → {W : PrintFrame E (K k)} →
    {out : Fin (K k)} → (C : Ctx W out n) → n+p.space≤K k → Printer W out (fun e => p.eval (C.env e))
  | .bits bs, _, _, _, W, out, _, _ => ⟨pushWord out bs,.constant (bs.length+1),
      fun e _ acc => by simpa using within_pushWord out bs (mset (W.base e) out acc)⟩
  | .cat p q, _, _, _, _, _, C, h =>
    (compiler p C (by simp [Expr.space] at h;omega)).cat (compiler q C (by simp [Expr.space] at h;omega))
  | .equal a b p q, _, _, _, _, _, C, h =>
    test C a b (compiler p C (by simp [Expr.space] at h;omega)) (compiler q C (by simp [Expr.space] at h;omega))
  | .capture key p q, _, k, n, W, _, C, h => by
    have hn : n+1≤K k := by simp [Expr.space] at h;omega
    let a := compiler p (localCtx C hn) (by simp [Expr.space] at h;omega)
    let D := saveCtx C key hn (fun e => p.eval (C.env e)) a
    let b := compiler q D (by simp [Expr.space] at h;omega)
    exact bindPrinter C hn (fun e => p.eval (C.env e)) (fun e => q.eval (D.env e)) a b
  | .each src idx p q, _, k, n, W, out, C, h => by
    have hn : n+2≤K k := by simp [Expr.space] at h;omega
    let r := rangeRegs C src hn
    let D := loopCtx C src idx hn
    let a := compiler p D (by simp [Expr.space] at h;omega)
    let b := compiler q D (by simp [Expr.space] at h;omega)
    apply eachWord r W (fun e => C.env e src) (fun e h => C.val e h src)
      (fun e h => C.fresh e h r.idx (Nat.le_refl n))
      (fun e h => C.fresh e h r.left (Nat.le_succ n))
      (fun e h => C.tmp e h r.tmp (show 0<2 by decide)) C.cap (fun e h => C.bound e h src)
    intro bit
    cases bit
    · exact a
    · exact b

private def rootFrame (k : Nat) : PrintFrame Bits (K k) :=
  ⟨fun bs => mset (fun _ => []) (slot k 4) bs,List.length,fun _ => True⟩

private def rootCtx (k : Nat) : Ctx (rootFrame k) (slot k 2) 5 where
  env bs _ := bs
  reg _ := slot k 4
  cap := .input
  bound _ _ _ := Nat.le_refl _
  val _ _ _ := by simp [rootFrame]
  lo _ := by simp
  hi _ := by simp
  dis _ := by intro h; have := congrArg Fin.val h; simp at this
  olo := by simp
  ohi := by simp
  tmp bs _ j hj := by simp [rootFrame,show j.val≠4 by omega]
  fresh bs _ j hj := by simp [rootFrame,show j.val≠4 by omega]

/-- Evaluation of every bounded binary query is a total polynomial-time
    one-tape transduction. The input word is available in every free variable. -/
def transduction (p : Expr) : Transduction (fun bs => p.eval (fun _ => bs)) := by
  let k := p.space
  let P := compiler p (rootCtx k) (by simp [K,k,Nat.add_comm])
  apply (seq (moveAll (slot k 3) (slot k 4)) P.code).toTransduction (slot k 3) (slot k 2) _
    (.add (.add (.mul (.constant 3) .input) (.constant 2)) P.clock)
  intro bs
  have diff : slot k 3≠slot k 4 := by intro h;have := congrArg Fin.val h;simp at this
  have hm := within_moveAll diff (initMem (slot k 3) bs)
  simp only [initMem_self,initMem_ne diff.symm,List.reverse_reverse,List.append_nil,List.length_reverse] at hm
  have hh : mset (mset (initMem (slot k 3) bs) (slot k 3) []) (slot k 4) bs=(rootFrame k).base bs := by
    simp [initMem,rootFrame,mset_self_eq]
  rw [hh] at hm
  have hr := P.run bs trivial []
  have h0 : (rootFrame k).base bs (slot k 2)=[] := by simp [rootFrame]
  rw [mset_self_eq _ _ h0] at hr
  exact ⟨_,hm.seq hr,by simp [rootCtx]⟩

def copy (i : Nat) : Expr := .each i 0 (.bits [false]) (.bits [true])
def reverse (p : Expr) : Expr := .capture 0 p (copy 0)
def letWord (i : Nat) (p body : Expr) : Expr := .capture i (reverse p) body
def len (i : Nat) : Expr := .each i 0 (.bits [true]) (.bits [true])
def forRange (src idx : Nat) (p : Expr) : Expr := .each src idx p p

private theorem enum_copy (bs : Bits) (i : Nat) :
    enumerate i (fun _ b => if b then [true] else [false]) bs=bs := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [enumerate,ih]

@[simp] theorem eval_copy (v : Env) (i : Nat) : (copy i).eval v=v i := enum_copy .. 
@[simp] theorem eval_reverse (v : Env) (p : Expr) : (reverse p).eval v=(p.eval v).reverse := by
  simp [reverse,Expr.eval,save]
@[simp] theorem eval_letWord (v : Env) (i : Nat) (p q : Expr) :
    (letWord i p q).eval v=q.eval (save v i (p.eval v)) := by simp [letWord,Expr.eval]

end DiceReduction.FormulaLayoutBit.Query
