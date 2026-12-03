import DiceReduction.GraphBitBlueprint
import DiceReduction.GraphBitBranch

namespace DiceReduction.GraphBit.SourceMachine
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Graph Plane TableRead Template

private structure Inputs where
  mem : Mem K
  val : Var → Nat
  limit : Nat

structure Ready (m : Mem K) (a : Var → Nat) (lim : Nat) : Prop where
  get : ∀ v, m v.reg = ticks (a v)
  bound : ∀ v, a v ≤ lim
  scratch : ∀ j : Fin K, 15 ≤ j.val → m j = []

private def layout : PrintFrame Inputs K where
  base i := i.mem
  size i := i.limit
  valid i := Ready i.mem i.val i.limit

private def w (ps : List Piece) :
    Cook.Bit.Printer layout 4 (fun e => ps.flatMap (Piece.bits e.val)) :=
  writer (W:=layout) (value:=Inputs.val) ⟨fun _ h => h.get,fun _ h => h.bound,fun _ h => h.scratch 18 (by decide)⟩
    (fun _ h => h.scratch) ps

def write (ps : List Piece) := (w ps).code
def writeClock (ps : List Piece) := (w ps).clock

theorem write_run (ps : List Piece) (m : Mem K) (a : Var → Nat) (lim : Nat) (ok : Ready m a lim) :
    (write ps).Within m ((writeClock ps).eval lim) ()
      (mset m 4 ((ps.flatMap (Piece.bits a)).reverse ++ m 4)) := by
  have hh := (w ps).run ⟨m,a,lim⟩ ok (m 4)
  change (write ps).Within (mset m 4 (m 4)) _ () _ at hh
  rwa [mset_self_eq m 4 rfl] at hh

inductive Job | main | proxy | tail | markMain | markProxy
deriving DecidableEq

def pieces (job : Job) (last bridge two : Bool) : List Piece :=
  match job with
  | .main => ringPieces (ringKeys false last bridge two)
  | .proxy => ringPieces (ringKeys true last bridge two)
  | .tail => diskPieces (if two then .binary else .fixed) (boxKeys bridge two)
  | .markMain => diskPieces .mark [mainMark]
  | .markProxy => diskPieces .mark [proxyMark]

/-- The branch clock dominates each of its two statically compiled finite alternatives. -/
private def both (p : Bool → Polynomial) := Polynomial.add (p false) (p true)
private theorem both_bound (p : Bool → Polynomial) (b : Bool) (n : Nat) :
    (p b).eval n ≤ (both p).eval n := by cases b <;> simp [both,Polynomial.eval]

def payloadClock (job : Job) := both fun l => both fun b => both fun e => writeClock (pieces job l b e)
private theorem payload_bound (job : Job) (l b e : Bool) (n : Nat) :
    (writeClock (pieces job l b e)).eval n ≤ (payloadClock job).eval n :=
  Nat.le_trans (both_bound (fun e' => writeClock (pieces job l b e')) e n)
    (Nat.le_trans (both_bound (fun b' => both (fun e' => writeClock (pieces job l b' e'))) b n)
      (both_bound (fun l' => both (fun b' => both (fun e' => writeClock (pieces job l' b' e')))) l n))

private def released (job : Job) (last two : Bool) : DRoutine K Unit :=
  seq (write (pieces job last false two)) (seq (clearStack 8) (clearStack 9))

private def fanCode (job : Job) (last : Bool) (idx : Fin K) (incoming : Bool) :=
  bind (lookup idx incoming) (released job last)

private def indexedCode (job : Job) (last : Bool) (bridge : Bool) : DRoutine K Unit :=
  if bridge then write (pieces job last true false)
  else match job with
    | .tail => fanCode job last 5 false
    | .main | .proxy => fanCode job last 6 true
    | _ => write (pieces job last false false)

private def afterLast (job : Job) (nonempty : Bool) : DRoutine K Unit :=
  match job with
  | .markMain | .markProxy => write (pieces job (!nonempty) false false)
  | .tail => bind (less 2 5) (indexedCode job (!nonempty))
  | .main | .proxy => bind (less 5 2) (indexedCode job (!nonempty))

def jobCode (job : Job) : DRoutine K Unit := bind (testNonempty 6) (afterLast job)

def jobBits {n : Nat} (t : AdjacencyTables (n+1)) (j : Fin (2*n+1)) (job : Job) : Bits :=
  let i := t.incidence.cut
  match job with
  | .main => true :: BitCompiler.encodeList unary (expectedRing i j false)
  | .proxy => true :: BitCompiler.encodeList unary (expectedRing i j true)
  | .markMain => diskWord i (markBox (.main j.succ))
  | .markProxy => diskWord i (markBox (.proxy j))
  | .tail => diskWord i (tailBox i.small j)

structure AtRow {n : Nat} (t : AdjacencyTables (n+1)) (j : Fin (2*n+1)) (m : Mem K) (lim : Nat) : Prop where
  ready : Ready m (rowValue j 0 0) lim
  count : m 2 = ticks n
  source : m 10 = (rows t).flatMap rowBits
  space : ∀ r : Fin K, 11 ≤ r.val → m r = []
  length : (m 10).length ≤ lim

private theorem with_port {n : Nat} (t : AdjacencyTables (n+1)) (j : Fin (2*n+1))
    (m : Mem K) (lim : Nat) (atRow : AtRow t j m lim) (job : Job) (last incoming : Bool)
    (idx : Fin K) (pos : Fin (n+1)) (hs : m idx = ticks pos.val)
    (hi : idx ≠ 11 ∧ idx ≠ 12 ∧ idx ≠ 13) :
    let p := if incoming then t.incidence.incoming pos else t.incidence.outgoing pos
    let bits := (pieces job last false p.extra.isSome).flatMap (Piece.bits (rowValue j p.first.val (extraVal p)))
    (fanCode job last idx incoming).Within m (52*lim+40+(payloadClock job).eval lim) ()
      (mset m 4 (bits.reverse ++ m 4)) := by
  let p := if incoming then t.incidence.incoming pos else t.incidence.outgoing pos
  let body := pieces job last false p.extra.isSome
  let value := rowValue j p.first.val (extraVal p)
  let u := mset (mset m 8 (ticks p.first.val)) 9 (ticks (extraVal p))
  have first0 : m 8 = [] := atRow.ready.get .first
  have extra0 : m 9 = [] := atRow.ready.get .extra
  have look := lookup_table t pos idx incoming m hs atRow.source hi first0 extra0
    (atRow.space 11 (by decide)) (atRow.space 12 (by decide)) (atRow.space 13 (by decide))
  have big : 2*n+1 ≤ lim := atRow.ready.bound .radix
  have firstLe : p.first.val ≤ n := Nat.le_of_lt_succ p.first.isLt
  have exLe : extraVal p ≤ n := by
    cases he : p.extra with
    | none => simp [extraVal,he]
    | some v => simpa [extraVal,he] using Nat.le_of_lt_succ v.isLt
  have ready : Ready u value lim := {
    get := fun v => by
      cases v <;> simp [u,value,rowValue,values,Var.reg] <;> first
        | exact atRow.ready.get .radix | exact atRow.ready.get .index | exact atRow.ready.get .left
    bound := fun v => by
      cases v <;> simp [value,rowValue,values] <;> have hj := j.isLt <;> omega
    scratch := fun r hr => by
      have h8 : r≠8 := by intro h; subst r; contradiction
      have h9 : r≠9 := by intro h; subst r; contradiction
      simpa [u,h8,h9] using atRow.ready.scratch r hr }
  let data := body.flatMap (Piece.bits value)
  let ord := data.reverse ++ m 4
  have wr := write_run body u value lim ready
  rw [show u 4=m 4 from by simp [u]] at wr
  have cl := within_clearStack 8 (mset u 4 ord)
  have m8 : mset (mset u 4 ord) 8 [] = mset (mset m 9 (ticks (extraVal p))) 4 ord := by
    unfold u
    rw [mset_comm _ (show (4:Fin K) ≠ 8 by decide),mset_comm _ (show (9:Fin K) ≠ 8 by decide),
      mset_mset_same,mset_self_eq m 8 first0]
  rw [show mset u 4 ord 8=ticks p.first.val from by simp [u],List.length_replicate,m8] at cl
  have cr := within_clearStack 9 (mset (mset m 9 (ticks (extraVal p))) 4 ord)
  rw [show mset (mset m 9 (ticks (extraVal p))) 4 ord 9=ticks (extraVal p) from by simp,
    List.length_replicate,mset_comm _ (show (4:Fin K) ≠ 9 by decide),mset_mset_same,mset_self_eq m 9 extra0] at cr
  have rest : (released job last p.extra.isSome).Within u _ () (mset m 4 ord) := wr.seq (cl.seq cr)
  have total := Within.bind (f:=released job last) look rest
  have pc := payload_bound job last false p.extra.isSome lim
  have sz := atRow.length
  have pi := pos.isLt
  exact total.mono (by dsimp [body] at *; omega)

private def ringJob (p : Bool) : Job := if p then .proxy else .main

private theorem ring_pieces (p l b e : Bool) :
    pieces (ringJob p) l b e = ringPieces (ringKeys p l b e) := by cases p <;> rfl

private def lastAt {n} (j : Fin (2*n+1)) := decide (2*n-j.val=0)

private theorem indexed_ring {n : Nat} (t : AdjacencyTables (n+1)) (j : Fin (2*n+1))
    (m : Mem K) (lim : Nat) (hr : AtRow t j m lim) (p : Bool) :
    (indexedCode (ringJob p) (lastAt j) (decide (j.val<n))).Within m
      (52*lim+40+(payloadClock (ringJob p)).eval lim) ()
      (mset m 4 ((jobBits t j (ringJob p)).reverse ++ m 4)) := by
  have stream : jobBits t j (ringJob p) = true :: BitCompiler.encodeList unary (expectedRing t.incidence.cut j p) := by cases p <;> rfl
  rw [stream]
  by_cases h : j.val<n
  · simp only [decide_eq_true h,indexedCode,if_true]
    have run := write_run (pieces (ringJob p) (lastAt j) true false) m _ lim hr.ready
    rw [ring_pieces,ringPieces_bits] at run
    have he : (ringKeys p (lastAt j) true false).map (Key.val (rowValue j 0 0)) = _ := bridgeRing t j h p
    rw [he] at run
    rw [ring_pieces]
    apply run.mono
    have le := payload_bound (ringJob p) (lastAt j) true false lim
    rw [ring_pieces] at le
    omega
  · let pos : Fin (n+1) := ⟨2*n-j.val,by omega⟩
    let fan := t.incidence.incoming pos
    have run := with_port t j m lim hr (ringJob p) (lastAt j) true 6 pos (hr.ready.get .left) (by decide)
    change (fanCode (ringJob p) (lastAt j) 6 true).Within m _ ()
      (mset m 4 (((pieces (ringJob p) (lastAt j) false fan.extra.isSome).flatMap
        (Piece.bits (rowValue j fan.first.val (extraVal fan)))).reverse ++ m 4)) at run
    rw [ring_pieces,ringPieces_bits] at run
    have he : (ringKeys p (lastAt j) false fan.extra.isSome).map (Key.val (rowValue j fan.first.val (extraVal fan))) = _ := oldRing t j h p
    rw [he] at run
    cases p <;> simpa only [decide_eq_false h] using run

private theorem indexed_tail {n : Nat} (t : AdjacencyTables (n+1)) (j : Fin (2*n+1))
    (m : Mem K) (lim : Nat) (hr : AtRow t j m lim) :
    (indexedCode .tail (lastAt j) (decide (n<j.val))).Within m (52*lim+40+(payloadClock .tail).eval lim) ()
      (mset m 4 ((jobBits t j .tail).reverse ++ m 4)) := by
  by_cases h : n<j.val
  · simp only [decide_eq_true h,indexedCode,if_true]
    have run := write_run (pieces .tail (lastAt j) true false) m _ lim hr.ready
    change (write _).Within m _ () (mset m 4 (((diskPieces .fixed (boxKeys true false)).flatMap _).reverse ++ _)) at run
    rw [bridgeBox t j h] at run
    apply run.mono
    have le := payload_bound .tail (lastAt j) true false lim
    omega
  · let pos : Fin (n+1) := ⟨j.val,by omega⟩
    let fan := t.incidence.outgoing pos
    have run := with_port t j m lim hr .tail (lastAt j) false 5 pos (hr.ready.get .index) (by decide)
    change (fanCode .tail (lastAt j) 5 false).Within m _ () (mset m 4
      (((diskPieces (if fan.extra.isSome then .binary else .fixed) (boxKeys false fan.extra.isSome)).flatMap
        (Piece.bits (rowValue j fan.first.val (extraVal fan)))).reverse ++ _)) at run
    rw [oldBox t j (Nat.le_of_not_gt h)] at run
    simpa only [decide_eq_false h] using run

def jobClock (job : Job) : Polynomial :=
  .add (.add (.mul (.constant 82) .input) (.constant 64)) (payloadClock job)

theorem job_run {n : Nat} (t : AdjacencyTables (n+1)) (j : Fin (2*n+1)) (job : Job)
    (m : Mem K) (lim : Nat) (hr : AtRow t j m lim) :
    (jobCode job).Within m ((jobClock job).eval lim) () (mset m 4 ((jobBits t j job).reverse ++ m 4)) := by
  have last := within_nonempty 6 m
  have hcheck : (!(m 6).isEmpty) = !(lastAt j) := by
    rw [show m 6 = ticks (2*n-j.val) from hr.ready.get .left]
    cases he : 2*n-j.val <;> simp [lastAt,ticks,he,List.replicate_succ]
  rw [hcheck] at last
  have top : 2*n+1≤lim := hr.ready.bound .radix
  have hj := j.isLt
  have ix : m 5=ticks j.val := hr.ready.get .index
  have rel (a b : Fin K) (u v : Nat) (ha : a≠14 ∧ a≠17) (hb : b≠14 ∧ b≠15 ∧ b≠17)
      (hu : m a=ticks u) (hv : m b=ticks v) :=
    within_less a b m u v ha hb hu hv (hr.space 14 (by decide)) (hr.space 15 (by decide)) (hr.space 17 (by decide))
  have mainRun (p : Bool) : (jobCode (ringJob p)).Within m ((jobClock (ringJob p)).eval lim) ()
      (mset m 4 ((jobBits t j (ringJob p)).reverse ++ m 4)) := by
    have cs := rel 5 2 j.val n (by decide) (by decide) ix hr.count
    have send := Within.bind (f:=indexedCode (ringJob p) (lastAt j)) cs (indexed_ring t j m lim hr p)
    have start : afterLast (ringJob p) (!(lastAt j)) =
        bind (less 5 2) (indexedCode (ringJob p) (lastAt j)) := by cases p <;> simp [afterLast,ringJob]
    rw [← start] at send
    apply (Within.bind (f:=afterLast (ringJob p)) last send).mono
    simp only [jobClock,Polynomial.eval]; omega
  cases job with
  | main => exact mainRun false
  | proxy => exact mainRun true
  | tail =>
    have cs := rel 2 5 n j.val (by decide) (by decide) hr.count ix
    have send := Within.bind (f:=indexedCode .tail (lastAt j)) cs (indexed_tail t j m lim hr)
    have start : afterLast .tail (!(lastAt j)) = bind (less 2 5) (indexedCode .tail (lastAt j)) := by simp [afterLast]
    rw [← start] at send
    apply (Within.bind (f:=afterLast .tail) last send).mono
    simp only [jobClock,Polynomial.eval]; omega
  | markMain | markProxy =>
    first
    | have run := write_run (pieces .markMain (lastAt j) false false) m _ lim hr.ready
      have hword := markDisk_bits t.incidence.cut (.main j.succ) (rowValue j 0 0) mainMark (by
        simp [mainMark,simple,zero,plusOne,Lin.val,Template.Key.val,rowValue,values,contactKey])
      change _ = jobBits t j .markMain at hword
      rw [show pieces .markMain (lastAt j) false false = diskPieces .mark [mainMark] from rfl,hword] at run
      have step := run
      rw [← show afterLast .markMain (!(lastAt j)) = write (diskPieces .mark [mainMark]) from rfl] at step
      apply (Within.bind (f:=afterLast .markMain) last step).mono
      have le := payload_bound .markMain (lastAt j) false false lim
      change (writeClock (diskPieces .mark [mainMark])).eval lim ≤ _ at le
      simp only [jobClock,Polynomial.eval]; omega
    | have run := write_run (pieces .markProxy (lastAt j) false false) m _ lim hr.ready
      have hword := markDisk_bits t.incidence.cut (.proxy j) (rowValue j 0 0) proxyMark (by
        simp [proxyMark,simple,zero,register,Lin.val,Template.Key.val,rowValue,values,contactKey])
      change _ = jobBits t j .markProxy at hword
      rw [show pieces .markProxy (lastAt j) false false = diskPieces .mark [proxyMark] from rfl,hword] at run
      have step := run
      rw [← show afterLast .markProxy (!(lastAt j)) = write (diskPieces .mark [proxyMark]) from rfl] at step
      apply (Within.bind (f:=afterLast .markProxy) last step).mono
      have le := payload_bound .markProxy (lastAt j) false false lim
      change (writeClock (diskPieces .mark [proxyMark])).eval lim ≤ _ at le
      simp only [jobClock,Polynomial.eval]; omega

end DiceReduction.GraphBit.SourceMachine