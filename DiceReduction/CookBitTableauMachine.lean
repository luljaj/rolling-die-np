import DiceReduction.CookBitWriter
import DiceReduction.CookBitTableau

namespace DiceReduction.Cook.Bit.TableauStage
open Complexity (Bits)
open DRoutine
set_option linter.constructorNameAsVariable false

/-- Low-numbered tracks are shared by all expressions. Each nested loop gets
    two additional tracks, which are disjoint from its enclosing environment. -/
abbrev K (extra : Nat) := extra+10
def slot (k : Nat) (i : Fin 10) : Fin (K k) := ⟨i.val, by have := i.isLt; simp [K]; omega⟩
@[simp] theorem slot_val (k : Nat) (i : Fin 10) : (slot k i).val = i.val := rfl

@[local simp] private theorem fin10_3 : (3 : Fin 10).val = 3 := rfl
@[local simp] private theorem fin10_4 : (4 : Fin 10).val = 4 := rfl
@[local simp] private theorem fin10_5 : (5 : Fin 10).val = 5 := rfl
@[local simp] private theorem fin10_6 : (6 : Fin 10).val = 6 := rfl
@[local simp] private theorem fin10_7 : (7 : Fin 10).val = 7 := rfl
@[local simp] private theorem fin10_8 : (8 : Fin 10).val = 8 := rfl
@[local simp] private theorem fin10_9 : (9 : Fin 10).val = 9 := rfl

private theorem lookup_set {k : Nat} (m : Mem k) (i j : Fin k) (v : Bits) :
    mset m i v j = if j.val = i.val then v else m j := by simp [mset, Fin.ext_iff]
attribute [local simp] lookup_set

def dropLoop {k : Nat} (count xs : Fin k) : DRoutine k Unit :=
  whileSome count (fun _ => bind (pop xs) (fun _ => pure ()))

private theorem drop_run {k : Nat} {count xs : Fin k} (ne : count ≠ xs) (n : Nat)
    (m : Mem k) (hn : m count = List.replicate n true) :
    (dropLoop count xs).Within m (5*n+2) ()
      (mset (mset m count []) xs ((m xs).drop n)) := by
  let next : Option Bool → DRoutine k (Option Unit) := fun
    | none => pure (some ())
    | some _ => seq (bind (pop xs) (fun _ => pure ())) (pure none)
  have hv : count.val ≠ xs.val := fun h => ne (Fin.ext h)
  induction n generalizing m with
  | zero =>
    have hp := within_pop_nil count (m:=m) hn
    have hs : (bind (pop count) next).Within m 2 (some ()) m :=
      Within.bind (f:=next) hp (within_pure (some ()) m)
    have hnil : m count = [] := hn
    simpa only [Nat.mul_zero,Nat.zero_add,List.drop_zero,mset_self_eq m count hnil,
      mset_self_eq m xs rfl] using Within.loop_done hs
  | succ n ih =>
    have hp := within_pop_cons count (m:=m) (b:=true) (bs:=List.replicate n true)
      (by simpa [List.replicate_succ] using hn)
    let m' := mset m count (List.replicate n true)
    let m'' := mset m' xs (m' xs).tail
    have hx := within_pop xs m'
    have hs : (bind (pop count) next).Within m 4 none m'' :=
      Within.bind (f:=next) hp ((Within.bind (f:=fun _ => pure ()) hx (within_pure () m'')).seq (within_pure none m''))
    have hr := ih m'' (by simp [m'',m',hv])
    have heq : mset (mset m'' count []) xs ((m'' xs).drop n) =
        mset (mset m count []) xs ((m xs).drop (n+1)) := by
      funext i
      by_cases e : i.val=xs.val
      · simp [m'',m', e, Ne.symm hv, List.tail_drop]
      · simp [m'',m',e]
        split <;> simp_all
    rw [heq] at hr
    exact (Within.loop_more hs hr).mono (by omega)

def probe (k : Nat) (idx : Fin (K k)) : DRoutine (K k) (Option Bool) :=
  seq (copyAll (slot k 1) (slot k 2) (slot k 4))
    (seq (copyAll idx (slot k 3) (slot k 4))
      (seq (dropLoop (slot k 3) (slot k 2))
        (bind (pop (slot k 2)) (fun answer => seq (clearStack (slot k 2)) (pure answer)))))

private theorem probe_run (k : Nat) (idx : Fin (K k)) (hi : 6 ≤ idx.val)
    (m : Mem (K k)) (n : Nat) (hn : m idx = List.replicate n true)
    (h2 : m (slot k 2)=[]) (h3 : m (slot k 3)=[]) (h4 : m (slot k 4)=[]) :
    (probe k idx).Within m (10*(m (slot k 1)).length + 12*n+20) (m (slot k 1))[n]? m := by
  have hidx2 : idx.val ≠ 2 := by omega
  have hidx3 : idx.val ≠ 3 := by omega
  have hidx4 : idx.val ≠ 4 := by omega
  let x := m (slot k 1)
  have hcopy := within_copyAll (src:=slot k 1) (dst:=slot k 2) (tmp:=slot k 4)
    (by intro e; have := congrArg Fin.val e; simp at this)
    (by intro e; have := congrArg Fin.val e; simp at this)
    (by intro e; have := congrArg Fin.val e; simp at this) m h4
  rw [h2,List.append_nil] at hcopy
  let m1 := mset m (slot k 2) x
  have hcnt := within_copyAll (src:=idx) (dst:=slot k 3) (tmp:=slot k 4)
    (fun e => hidx3 (congrArg Fin.val e)) (fun e => hidx4 (congrArg Fin.val e))
    (by intro e; have := congrArg Fin.val e; simp at this) m1 (by simp [m1,h4])
  have hidx : m1 idx = List.replicate n true := by simp [m1,hidx2,hn]
  simp only [hidx, List.length_replicate] at hcnt
  have hm13 : m1 (slot k 3)=[] := by simp [m1,h3]
  rw [hm13,List.append_nil] at hcnt
  let m2 := mset m1 (slot k 3) (List.replicate n true)
  have hdrop := drop_run (count:=slot k 3) (xs:=slot k 2)
    (by intro e; have := congrArg Fin.val e; simp at this) n m2 (by simp [m2])
  have hx : m2 (slot k 2) = x := by simp [m2,m1]
  rw [hx] at hdrop
  let m3 := mset (mset m2 (slot k 3) []) (slot k 2) (x.drop n)
  have hpop := within_pop (slot k 2) m3
  have hm32 : m3 (slot k 2) = x.drop n := by simp [m3]
  rw [hm32] at hpop
  let m4 := mset m3 (slot k 2) (x.drop n).tail
  have hclear := within_clearStack (slot k 2) m4
  have hm42 : m4 (slot k 2) = (x.drop n).tail := by simp [m4]
  rw [hm42] at hclear
  have hfinal : mset m4 (slot k 2) [] = m := by
    funext j
    by_cases e2 : j = slot k 2
    · subst j; simp [m4,h2]
    by_cases e3 : j = slot k 3
    · subst j; simp [m4,m3,m2,h3]
    · simp [m4,m3,m2,m1, show j.val ≠ 2 from fun h => e2 (Fin.ext h),
        show j.val ≠ 3 from fun h => e3 (Fin.ext h)]
  rw [hfinal] at hclear
  have h := hcopy.seq (hcnt.seq (hdrop.seq (Within.bind
    (f:=fun answer => seq (clearStack (slot k 2)) (pure answer)) hpop
    (hclear.seq (within_pure (x.drop n).head? m)))))
  have hl : (x.drop n).tail.length ≤ x.length := by simp <;> omega
  have hh : (x.drop n).head? = x[n]? := by simp
  rw [hh] at h
  exact h.mono (by dsimp [x] at *; omega)


def Stream.depth : Stream → Nat
  | .bits _ => 0
  | .cat p q => max p.depth q.depth
  | .each _ _ p => p.depth+1
  | .ne _ _ p => p.depth
  | .input _ p q s => max p.depth (max q.depth s.depth)

structure Context (W : PrintFrame E (K k)) (next : Nat) where
  x : E → Bits
  env : E → Env
  reg : Ref → Fin (K k)
  lo : ∀ r, 6 ≤ (reg r).val
  hi : ∀ r, (reg r).val < next
  numbered : ∀ e, W.valid e → ∀ r, W.base e (reg r) = List.replicate (env e r) true
  data : ∀ e, W.valid e → W.base e (slot k 1) = x e
  scratch : ∀ e, W.valid e → ∀ i : Fin 10, 2 ≤ i.val → i.val ≤ 5 → W.base e (slot k i) = []
  fresh : ∀ e, W.valid e → ∀ s : Fin (K k), next ≤ s.val → W.base e s = []
  bound : ∀ e, W.valid e → ∀ r, env e r ≤ W.size e
  length : ∀ e, W.valid e → (x e).length ≤ W.size e

private def regs {W : PrintFrame E (K k)} (C : Context W n) (src : Ref) (hn : n+2 ≤ K k) :
    RangeRegs (K k) (slot k 0) :=
  let i : Fin (K k) := ⟨n,by omega⟩
  let l : Fin (K k) := ⟨n+1,by omega⟩
  have h1 := C.lo src
  have h2 := C.hi src
  { src := C.reg src, idx := i, left := l, tmp := slot k 4,
    si := fun e => by have eq := congrArg Fin.val e; change (C.reg src).val=n at eq; omega
    sl := fun e => by have eq := congrArg Fin.val e; change (C.reg src).val=n+1 at eq; omega
    st := fun e => by have eq := congrArg Fin.val e; change (C.reg src).val=4 at eq; omega
    il := fun e => by have eq := congrArg Fin.val e; change n=n+1 at eq; omega
    it := fun e => by have eq := congrArg Fin.val e; change n=4 at eq; omega
    lt' := fun e => by have eq := congrArg Fin.val e; change n+1=4 at eq; omega
    so := fun e => by have eq := congrArg Fin.val e; change (C.reg src).val=0 at eq; omega
    io := fun e => by have eq := congrArg Fin.val e; change n=0 at eq; omega
    lo := fun e => by have eq := congrArg Fin.val e; change n+1=0 at eq; omega
    to' := fun e => by have eq := congrArg Fin.val e; change 4=0 at eq; omega }

private def extend {W : PrintFrame E (K k)} (C : Context W n) (src idx : Ref) (hn : n+2 ≤ K k) :
    Context ((regs C src hn).frame W (fun e => C.env e src)) (n+2) where
  x z := C.x z.1
  env z := set (C.env z.1) idx z.2.1
  reg r := if r=idx then (regs C src hn).idx else C.reg r
  lo r := by split <;> first | exact C.lo r | have := C.hi r; have := C.lo r; change 6 ≤ n; omega
  hi r := by split <;> first | change n < n+2; omega | have := C.hi r; omega
  numbered z h r := by
    obtain ⟨e,i,l⟩ := z
    have he := h.1
    simp only [RangeRegs.frame, regs, lookup_set, set]
    by_cases eq : r=idx
    · simp [eq]
    · have h1 := C.hi r
      simp [eq, show (C.reg r).val ≠ n+1 by omega, show (C.reg r).val ≠ n by omega, C.numbered e he]
  data z h := by
    have := C.lo src; have := C.hi src
    simp [RangeRegs.frame, regs, show 1≠n+1 by omega, show 1≠n by omega, C.data z.1 h.1]
  scratch z h i hlo hhi := by
    have := C.lo src; have := C.hi src
    simp [RangeRegs.frame, regs, show i.val≠n+1 by omega, show i.val≠n by omega, C.scratch z.1 h.1 i hlo hhi]
  fresh z h s hs := by
    simp [RangeRegs.frame, regs, show s.val≠n+1 by omega, show s.val≠n by omega, C.fresh z.1 h.1 s (by omega)]
  bound z h r := by
    have hsum : z.2.1 + z.2.2 + 1 = C.env z.1 src := h.2
    have hb := C.bound z.1 h.1 src
    simp only [set, RangeRegs.frame]
    split
    · omega
    · exact C.bound z.1 h.1 r
  length z h := C.length z.1 h.1

private theorem list_range_flatMap (n : Nat) (f : Nat → List A) :
    (List.range' 0 n).flatMap f = (List.finRange n).flatMap (fun i => f i.val) := by
  have eq : (List.finRange n).map Fin.val = List.range' 0 n := by
    apply List.ext_getElem <;> simp
  rw [← eq,List.flatMap_map]

private def staticBits (W : PrintFrame E k) (o : Fin k) : (bs : Bits) → Printer W o (fun _ => bs)
  | [] => Printer.empty W o
  | b::tl => (Printer.bit W o b).cat (staticBits W o tl)

private def branchNe {W : PrintFrame E (K k)} (C : Context W n) (a b : Ref)
    {f : E → Bits} (p : Printer W (slot k 0) f) :
    Printer W (slot k 0) (fun e => if C.env e a = C.env e b then [] else f e) := by
  by_cases eq : C.reg a = C.reg b
  · apply (Printer.empty W (slot k 0)).congr
    intro e h
    have ha := C.numbered e h a
    have hb := C.numbered e h b
    rw [eq, hb] at ha
    have he := congrArg List.length ha
    simp only [List.length_replicate] at he
    simp [he]
  · let cond := eqLen (C.reg a) (C.reg b) (slot k 4) (slot k 5)
    let cont : Bool → DRoutine (K k) Unit := fun t => if t then pure () else p.code
    refine ⟨bind cond cont, .add (.mul (.constant 11) .input) (.add (.constant 12) p.clock), ?_⟩
    intro e h acc
    let m := mset (W.base e) (slot k 0) acc
    have sep (r : Ref) (i : Fin 10) (hi : i.val<6) : C.reg r ≠ slot k i := by
      intro eq; have := congrArg Fin.val eq; have := C.lo r; simp only [slot_val] at *; omega
    have hs := within_eqLen eq (sep a 4 (by decide)) (sep a 5 (by decide)) (sep b 4 (by decide))
      (sep b 5 (by decide)) (show slot k 4 ≠ slot k 5 by intro e; have := congrArg Fin.val e; simp at this)
      m (by simp [m,C.scratch e h 4 (by decide) (by decide)])
        (by simp [m,C.scratch e h 5 (by decide) (by decide)])
    have hreg (r : Ref) : m (C.reg r) = List.replicate (C.env e r) true := by
      have := C.lo r; simp [m, show (C.reg r).val≠0 by omega, C.numbered e h]
    simp only [hreg,List.length_replicate] at hs
    have hb := C.bound e h a
    by_cases he : C.env e a=C.env e b
    · simp only [he, decide_true, if_true] at hs ⊢
      have hd : (cont true).Within m 1 () m := within_pure () m
      simpa [m] using (Within.bind (f:=cont) hs hd).mono (show _ ≤ 11*W.size e + (12+p.clock.eval (W.size e)) by rw [← he]; omega)
    · simp only [he,decide_false,if_false] at hs ⊢
      exact (Within.bind (f:=cont) hs (p.run e h acc)).mono (by simp [Polynomial.eval]; omega)

private def branchInput {W : PrintFrame E (K k)} (C : Context W n) (j : Ref) {f g s : E → Bits}
    (blank : Printer W (slot k 0) f) (zero : Printer W (slot k 0) g) (one : Printer W (slot k 0) s) :
    Printer W (slot k 0) (fun e => match (C.x e)[C.env e j]? with
      | none => f e | some false => g e | some true => s e) := by
  let cont : Option Bool → DRoutine (K k) Unit := fun
    | none => blank.code | some false => zero.code | some true => one.code
  refine ⟨bind (probe k (C.reg j)) cont,
    .add (.add (.mul (.constant 22) .input) (.constant 20)) (.add blank.clock (.add zero.clock one.clock)), ?_⟩
  intro e h acc
  let m := mset (W.base e) (slot k 0) acc
  have hj := C.lo j
  have hp := probe_run k (C.reg j) hj m (C.env e j)
    (by simp [m, show (C.reg j).val≠0 by omega, C.numbered e h])
    (by simp [m,C.scratch e h 2 (by decide) (by decide)])
    (by simp [m,C.scratch e h 3 (by decide) (by decide)])
    (by simp [m,C.scratch e h 4 (by decide) (by decide)])
  have hx : m (slot k 1)=C.x e := by simp [m, C.data e h]
  rw [hx] at hp
  have hl := C.length e h
  have hn := C.bound e h j
  cases he : (C.x e)[C.env e j]? with
  | none =>
    rw [he] at hp
    exact (Within.bind (f:=cont) hp (blank.run e h acc)).mono (by simp [Polynomial.eval]; omega)
  | some b =>
    rw [he] at hp
    cases b with
    | false => exact (Within.bind (f:=cont) hp (zero.run e h acc)).mono (by simp [Polynomial.eval]; omega)
    | true => exact (Within.bind (f:=cont) hp (one.run e h acc)).mono (by simp [Polynomial.eval]; omega)

def compile : (p : Stream) → {E : Type} → {k n : Nat} → {W : PrintFrame E (K k)} →
    (C : Context W n) → n + 2*p.depth ≤ K k → Printer W (slot k 0) (fun e => p.eval (C.x e) (C.env e))
  | .bits bs, _, _, _, _, C, _ => staticBits _ _ bs
  | .cat p q, _, _, _, _, C, h =>
    (compile p C (by simp [Stream.depth] at h; omega)).cat (compile q C (by simp [Stream.depth] at h; omega))
  | .ne a b p, _, _, _, _, C, h => branchNe C a b (compile p C h)
  | .input j p q s, _, _, _, _, C, h =>
    branchInput C j (compile p C (by simp [Stream.depth] at h; omega))
      (compile q C (by simp [Stream.depth] at h; omega))
      (compile s C (by simp [Stream.depth] at h; omega))
  | .each src idx p, _, k, n, W, C, h => by
    have hn : n+2 ≤ K k := by simp [Stream.depth] at h; omega
    let r := regs C src hn
    let D := extend C src idx hn
    have hh : n+2+2*p.depth ≤ K k := by simp [Stream.depth] at h; omega
    let inner := compile p D hh
    let run := r.each W (fun e => C.env e src) (fun e h => C.numbered e h src)
      (fun e h => C.fresh e h r.idx (Nat.le_refl n))
      (fun e h => C.fresh e h r.left (Nat.le_succ n))
      (fun e h => C.scratch e h 4 (by decide) (by decide)) .input (fun e h => C.bound e h src)
      (f := fun e i => p.eval (C.x e) (set (C.env e) idx i)) inner
    exact run.congr fun e _ => list_range_flatMap _ _


private def memory (k : Nat) (x : Bits) (t : Nat) : Mem (K k) :=
  mset (mset (mset (fun _ => []) (slot k 1) x) (slot k 7) (List.replicate t true))
    (slot k 8) (List.replicate (t+1) true)

private def rootFrame (k : Nat) : PrintFrame Bits (K k) where
  base bs := memory k (splitUnaryPrefix bs).2 (splitUnaryPrefix bs).1
  size bs := bs.length+1
  valid _ := True

private def rootReg (k : Nat) : Ref → Fin (K k)
  | .time => slot k 7
  | .width => slot k 8
  | _ => slot k 6

private def rootContext (k : Nat) : Context (rootFrame k) 10 where
  x bs := (splitUnaryPrefix bs).2
  env bs := initialEnv (splitUnaryPrefix bs).1
  reg := rootReg k
  lo r := by cases r <;> simp [rootReg]
  hi r := by cases r <;> simp [rootReg]
  numbered bs _ r := by cases r <;> simp [rootFrame, memory, rootReg, initialEnv]
  data bs _ := by simp [rootFrame, memory]
  scratch bs _ i lo hi := by
    simp [rootFrame, memory, show i.val≠8 by omega, show i.val≠7 by omega, show i.val≠1 by omega]
  fresh bs _ s hs := by
    simp [rootFrame, memory, show s.val≠8 by omega, show s.val≠7 by omega, show s.val≠1 by omega]
  bound bs _ r := by
    have := splitUnaryPrefix_fst_le bs
    cases r <;> simp [rootFrame, initialEnv] <;> omega
  length bs _ := Nat.le_trans (splitUnaryPrefix_snd_le _) (Nat.le_succ _)

private def readHeader (k : Nat) : DRoutine (K k) Unit :=
  whileTrue (slot k 1) (seq (push (slot k 7) true) (push (slot k 8) true))

private theorem header_run (k : Nat) (bs : Bits) (t : Nat) :
    (readHeader k).Within (memory k bs t) (4*bs.length+2) ()
      (memory k (splitUnaryPrefix bs).2 (t+(splitUnaryPrefix bs).1)) := by
  let next : Option Bool → DRoutine (K k) (Option Unit) := fun
    | some true => seq (seq (push (slot k 7) true) (push (slot k 8) true)) (pure none)
    | _ => pure (some ())
  induction bs generalizing t with
  | nil =>
    have hp := within_pop_nil (slot k 1) (m:=memory k [] t) (by simp [memory])
    have hs : (bind (pop (slot k 1)) next).Within (memory k [] t) 2 (some ()) (memory k [] t) :=
      Within.bind (f:=next) hp (within_pure (some ()) _)
    exact Within.loop_done hs
  | cons b tl ih =>
    have hp := within_pop_cons (slot k 1) (m:=memory k (b::tl) t) (b:=b) (bs:=tl) (by simp [memory])
    have he : mset (memory k (b::tl) t) (slot k 1) tl = memory k tl t := by
      funext i
      by_cases e : i.val=1 <;> simp [memory,e]
    rw [he] at hp
    cases b with
    | false =>
      have hs : (bind (pop (slot k 1)) next).Within (memory k (false::tl) t) 2 (some ()) (memory k tl t) :=
        Within.bind (f:=next) hp (within_pure (some ()) _)
      exact (Within.loop_done hs).mono (by simp [splitUnaryPrefix] <;> omega)
    | true =>
      have h1 := within_push (slot k 7) true (memory k tl t)
      let m1 := mset (memory k tl t) (slot k 7) (true :: memory k tl t (slot k 7))
      have h2 := within_push (slot k 8) true m1
      have hm : mset m1 (slot k 8) (true :: m1 (slot k 8)) = memory k tl (t+1) := by
        funext i
        by_cases a : i.val=8 <;> by_cases b : i.val=7 <;> simp [m1,memory,a,b,List.replicate_succ]
      rw [hm] at h2
      have hs : (bind (pop (slot k 1)) next).Within (memory k (true::tl) t) 4 none (memory k tl (t+1)) :=
        Within.bind (f:=next) hp ((h1.seq h2).seq (within_pure none _))
      simpa [splitUnaryPrefix, List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm] using Within.loop_more hs (ih (t+1))

private def prepare (k : Nat) : DRoutine (K k) Unit :=
  seq (moveAll (slot k 9) (slot k 1)) (seq (push (slot k 8) true) (readHeader k))

private theorem prepare_run (k : Nat) (bs : Bits) :
    (prepare k).Within (initMem (slot k 9) bs) (7*bs.length+5) () ((rootFrame k).base bs) := by
  have hm := within_moveAll (src:=slot k 9) (dst:=slot k 1)
    (by intro e; have := congrArg Fin.val e; simp at this) (initMem (slot k 9) bs)
  have hne : slot k 1 ≠ slot k 9 := by intro e; have := congrArg Fin.val e; simp at this
  simp only [initMem_self, List.length_reverse, List.reverse_reverse, initMem_ne hne,List.append_nil] at hm
  let m1 := mset (mset (initMem (slot k 9) bs) (slot k 9) []) (slot k 1) bs
  have hp := within_push (slot k 8) true m1
  have he : mset m1 (slot k 8) (true :: m1 (slot k 8)) = memory k bs 0 := by
    funext i; by_cases e : i.val=7 <;> simp [m1,initMem,memory,e]
  rw [he] at hp
  have hh := header_run k bs 0
  simp only [Nat.zero_add] at hh
  exact (hm.seq (hp.seq hh)).mono (by omega)

def tableauBits (M : Turing q a) (bs : Bits) : Bits :=
  encodeCNF (numTableau M (splitUnaryPrefix bs).2 (splitUnaryPrefix bs).1)

private def extra (p : Stream) := 2*p.depth

def streamTransduction (p : Stream) : Complexity.Transduction
    (fun bs => p.eval (splitUnaryPrefix bs).2 (initialEnv (splitUnaryPrefix bs).1)) := by
  let k := extra p
  let C := rootContext k
  let P := compile p C (by simp [K,k,extra,Nat.add_comm])
  apply (seq (prepare k) P.code).toTransduction (slot k 9) (slot k 0) _
    (.add (.add (.mul (.constant 7) .input) (.constant 5)) (P.clock.comp (.add .input (.constant 1))))
  intro bs
  have hp := prepare_run k bs
  have hr := P.run bs trivial []
  have h0 : (rootFrame k).base bs (slot k 0) = [] := by simp [rootFrame,memory]
  rw [mset_self_eq _ _ h0] at hr
  refine ⟨_, (hp.seq hr).mono ?_, ?_⟩
  · simp [Polynomial.eval,rootFrame]
  · simp [C,rootContext]

/-- Emits a numbered CNF tableau from a unary clock prefix and an input word. -/
def tableauTransduction (M : Turing q a) : Complexity.Transduction (tableauBits M) := by
  have eq : (fun bs => (program M).eval (splitUnaryPrefix bs).2 (initialEnv (splitUnaryPrefix bs).1)) =
      tableauBits M := funext fun bs => program_eval M _ _
  exact eq ▸ streamTransduction (program M)

end DiceReduction.Cook.Bit.TableauStage
