import DiceReduction.GraphBitRows
import DiceReduction.ClockedBitRoutine

namespace DiceReduction.GraphBit.SourceMachine
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Graph Plane TableRead Template

structure Input where
  n : Nat
  table : AdjacencyTables (n+1)

def Input.count (e : Input) := 2*e.n+1
def Input.raw (e : Input) := (rows e.table).flatMap rowBits
def Input.lim (e : Input) := 2*(encodeTables e.table).length+2
def Input.base (e : Input) : Mem K := fun r =>
  if r=2 then ticks e.n else if r=3 then ticks e.count else if r=10 then e.raw else []

private theorem counts (e : Input) : e.count ≤ e.lim ∧ e.raw.length ≤ e.lim := by
  simp [Input.lim,Input.raw,Input.count,encodeTables_eq,unary]; omega

private def frame : PrintFrame Input K where
  base := Input.base
  size := Input.lim
  valid _ := True

private def regs : RangeRegs K 4 where
  src := 3
  idx := 5
  left := 6
  tmp := 7
  si := by decide
  sl := by decide
  st := by decide
  il := by decide
  it := by decide
  lt' := by decide
  so := by decide
  io := by decide
  lo := by decide
  to' := by decide

private def atBits (job : Job) (e : Input) (i : Nat) : Bits :=
  if h : i<e.count then jobBits e.table ⟨i,h⟩ job else []

private def loopBody (job : Job) : Cook.Bit.Printer (regs.frame frame Input.count) 4
    (fun ⟨e,i,_⟩ => atBits job e i) where
  code := jobCode job
  clock := jobClock job
  run arg h acc := by
    rcases arg with ⟨e,i,left⟩
    have cnt : i+left+1=e.count := h.2
    let j : Fin e.count := ⟨i,by omega⟩
    have rem : 2*e.n-i=left := by dsimp [Input.count] at cnt; omega
    let m := mset (mset (mset e.base 5 (ticks i)) 6 (ticks left)) 4 acc
    have ready : Ready m (rowValue j 0 0) e.lim := {
      get := fun v => by cases v <;> simp [m,j,rowValue,values,Var.reg,Input.base,Input.count,rem]
      bound := fun v => by cases v <;> simp [rowValue,values,j] <;>
        have big := (counts e).1 <;> unfold Input.count at * <;> omega
      scratch := fun r hr => by
        have ne (z : Fin K) (hz : z.val<15) : r≠z := by intro eqv; subst r; omega
        simp [m,Input.base,ne 2 (by decide),ne 3 (by decide),ne 4 (by decide),ne 5 (by decide),
          ne 6 (by decide),ne 10 (by decide)] }
    have ctx : AtRow e.table j m e.lim := {
      ready := ready
      count := by simp [m,Input.base]
      source := by simp [m,Input.base,Input.raw]
      space := fun r hr => by
        have ne (z : Fin K) (hz : z.val<11) : r≠z := by intro eqv; subst r; omega
        simp [m,Input.base,ne 2 (by decide),ne 3 (by decide),ne 4 (by decide),ne 5 (by decide),
          ne 6 (by decide),ne 10 (by decide)]
      length := by simpa [m,Input.base] using (counts e).2 }
    have run := job_run e.table j job m e.lim ctx
    simpa [m,j,regs,frame,RangeRegs.frame,atBits,show i<e.count by omega] using run

private def every (job : Job) : Cook.Bit.Printer frame 4
    (fun e => (List.finRange e.count).flatMap (fun j => jobBits e.table j job)) :=
  (regs.each frame Input.count (fun e _ => by simp [regs,frame,Input.base])
    (fun e _ => by simp [regs,frame,Input.base]) (fun e _ => by simp [regs,frame,Input.base])
    (fun e _ => by simp [regs,frame,Input.base]) .input (fun e _ => (counts e).1)
    (f:=atBits job) (loopBody job)).congr (by
      intro e _
      have eqv : (List.finRange e.count).map Fin.val = List.range' 0 e.count := by
        apply List.ext_getElem <;> simp
      rw [← eqv,List.flatMap_map]
      simp [atBits]; rfl)

private def originValue (e : Input) := values e.count 0 0 0 0
private theorem base_ready (e : Input) : Ready e.base (originValue e) e.lim where
  get v := by cases v <;> simp [Input.base,originValue,values,Var.reg]
  bound v := by cases v <;> simp [originValue,values,(counts e).1]
  scratch j hj := by
    have ne (z : Fin K) (hz : z.val<15) : j≠z := by intro eqv; subst j; omega
    simp [Input.base,ne 2 (by decide),ne 3 (by decide),ne 10 (by decide)]

private def origin (parts : List Piece) : Cook.Bit.Printer frame 4
    (fun e => parts.flatMap (Piece.bits (originValue e))) where
  code := write parts
  clock := writeClock parts
  run e _ acc := by
    let m := mset e.base 4 acc
    have ready : Ready m (originValue e) e.lim := {
      get := fun v => by
        have ne : v.reg ≠ 4 := by cases v <;> decide
        simpa [m,ne] using (base_ready e).get v
      bound := (base_ready e).bound
      scratch := fun j hj => by
        have ne : j≠4 := by intro eqv; subst j; contradiction
        simpa [m,ne] using (base_ready e).scratch j hj }
    simpa [frame,m] using write_run parts m _ e.lim ready

private def rootRing : Cook.Bit.Printer frame 4 (fun e => true :: BitCompiler.encodeList unary
    ((e.table.incidence.cut.fan.ring (.main 0)).map (contactKey e.table.incidence.cut))) :=
  (origin (ringPieces rootKeys)).congr (fun e _ => rootRing_bits e.table _)

private def rootBox : Cook.Bit.Printer frame 4 (fun e => diskWord e.table.incidence.cut (markBox (.main 0))) :=
  (origin (diskPieces .mark [simple zero 0])).congr (fun e _ =>
    markDisk_bits e.table.incidence.cut (.main 0) _ _ (by simp [Key.val,Lin.val,simple,zero,contactKey]))

private theorem withFlags (enc : A → Bits) (xs : List A) :
    BitCompiler.encodeList enc xs = (xs.flatMap fun x => true :: enc x) ++ [false] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [BitCompiler.encodeList,ih,List.append_assoc]

/-- Print all original and proxy rings, then the mark disks and tail boxes,
in the order used by the geometric graph construction. -/
def graphWriter : Cook.Bit.Printer frame 4 (fun e => graphScene e.table) :=
  (rootRing.cat ((every .main).cat ((every .proxy).cat ((Cook.Bit.Printer.bit frame 4 false).cat
   (rootBox.cat ((every .markMain).cat ((every .markProxy).cat ((every .tail).cat
   (Cook.Bit.Printer.bit frame 4 false))))))))).congr (by
    intro e _
    simp only [graphScene,BitCompiler.encodeScene,numericBoxes,rings,boxes,vertices,Fan.lists,
      withFlags,List.flatMap_map,List.flatMap_append,List.map_append,Function.comp_def,
      BitCompiler.encodeDisk]
    rw [List.finRange_succ (n:=2*e.n+1)]
    simp only [List.flatMap_cons,List.flatMap_map,jobBits,expectedRing,diskWord,List.append_assoc,
      List.cons_append,Input.count]
    simp [withFlags,List.flatMap_map,List.append_assoc])

private def dropFirst : DRoutine K Unit := bind (pop 12) fun _ => pure ()

private def prepare : DRoutine K Unit :=
  seq (moveAll 0 12) (seq dropFirst (seq (storeUnary 2)
    (seq (copyAll 2 3 13) (seq (copyAll 2 3 13) (seq (push 3 true)
      (seq (moveAll 12 11) (moveAll 11 10)))))))

private theorem prepare_run (e : Input) :
    prepare.Within (initMem 0 (encodeTables e.table)) (30*(encodeTables e.table).length+32) () e.base := by
  let x := encodeTables e.table
  let emp : Mem K := fun _ => []
  have first := within_moveAll (src:=(0:Fin K)) (dst:=12) (by decide) (initMem 0 x)
  have clear : mset (initMem (k:=K) 0 x) 0 [] = emp := by
    unfold initMem; rw [mset_mset_same]; apply mset_self_eq; rfl
  rw [initMem_self,initMem_ne (show (12:Fin K)≠0 by decide),List.length_reverse,List.reverse_reverse,List.append_nil,clear] at first
  have hslice : x = true :: (unary e.n ++ e.raw) := by
    rw [show x=unary (e.n+1) ++ e.raw from encodeTables_eq e.table]; rfl
  have drop := within_pop_cons (m:=mset emp 12 x) 12 (b:=true) (bs:=unary e.n ++ e.raw) (by simp [hslice])
  rw [mset_mset_same] at drop
  have hd := Within.bind (f:=fun _ => pure ()) drop (within_pure () _)
  have read := store_unary 2 (by decide) e.n e.raw (mset emp 12 (unary e.n ++ e.raw)) (mset_same ..)
  simp [emp] at read
  let m1 := mset (mset emp 12 e.raw) 2 (ticks e.n)
  have c1 := within_copyAll (src:=(2:Fin K)) (dst:=3) (tmp:=13) (by decide) (by decide) (by decide) m1 (by simp [m1,emp])
  rw [show m1 2=ticks e.n from by simp [m1],show m1 3=[] from by simp [m1,emp],List.append_nil,List.length_replicate] at c1
  let m2 := mset m1 3 (ticks e.n)
  have c2 := within_copyAll (src:=(2:Fin K)) (dst:=3) (tmp:=13) (by decide) (by decide) (by decide) m2 (by simp [m2,m1,emp])
  rw [show m2 2=ticks e.n from by simp [m2,m1],show m2 3=ticks e.n from by simp [m2],List.length_replicate,
    show ticks e.n ++ ticks e.n=ticks (2*e.n) from by simp [ticks,Nat.two_mul],mset_mset_same] at c2
  have one := within_push (3 : Fin K) true (mset m1 3 (ticks (2*e.n)))
  rw [mset_same,mset_mset_same,show true::ticks (2*e.n)=ticks e.count from rfl] at one
  let m3 := mset m1 3 (ticks e.count)
  have mv := within_moveAll (src:=(12:Fin K)) (dst:=11) (by decide) m3
  rw [show m3 12=e.raw from by simp [m3,m1],show m3 11=[] from by simp [m3,m1,emp],List.append_nil] at mv
  let m4 := mset (mset m3 12 []) 11 e.raw.reverse
  have fin := within_moveAll (src:=(11:Fin K)) (dst:=10) (by decide) m4
  rw [show m4 11=e.raw.reverse from by simp [m4],show m4 10=[] from by simp [m4,m3,m1,emp],
    List.length_reverse,List.reverse_reverse,List.append_nil] at fin
  have done : mset (mset m4 11 []) 10 e.raw = e.base := by
    funext j
    by_cases a : j=2
    · subst j; simp [m4,m3,m1,Input.base,emp]
    by_cases b : j=3
    · subst j; simp [m4,m3,m1,Input.base,emp]
    by_cases c : j=10
    · subst j; simp [m4,m3,m1,Input.base,emp]
    by_cases d : j=11
    · subst j; simp [m4,m3,m1,Input.base,emp]
    by_cases f : j=12
    · subst j; simp [m4,m3,m1,Input.base,emp]
    simp [m4,m3,m1,Input.base,emp,a,b,c,d,f]
  rw [done] at fin
  have full := first.seq (hd.seq (read.seq (c1.seq (c2.seq (one.seq (mv.seq fin))))))
  apply full.mono
  simp only [x,encodeTables_eq,List.length_append,unary,List.length_replicate,List.length_cons,List.length_nil,Input.raw]
  omega

def program : DRoutine K Unit := seq prepare graphWriter.code

/-- The input clock uses the actual size of the serialized adjacency tables. -/
def programClock : Polynomial := .add (.add (.mul (.constant 30) .input) (.constant 32))
    (graphWriter.clock.comp (.add (.mul (.constant 2) .input) (.constant 2)))

theorem program_run {n : Nat} (t : AdjacencyTables (n+1)) :
    ∃ m, program.Within (initMem 0 (encodeTables t)) (programClock.eval (encodeTables t).length) () m ∧
      (m 4).reverse=graphScene t := by
  let e : Input := ⟨n,t⟩
  have prep := prepare_run e
  have print := graphWriter.run e True.intro []
  change graphWriter.code.Within (mset e.base 4 []) (graphWriter.clock.eval e.lim) ()
    (mset e.base 4 ((graphScene t).reverse ++ [])) at print
  rw [mset_self_eq e.base 4 (by simp [Input.base]),List.append_nil] at print
  refine ⟨_,(prep.seq print).mono ?_,?_⟩
  · simp [programClock,Polynomial.eval,Polynomial.eval_comp,Input.lim,e]
  · simp

end DiceReduction.GraphBit.SourceMachine

namespace DiceReduction.GraphBit
open Graph Cook.Bit

/-- Total binary source-graph phase. The fuel budget is polynomial on all words. -/
def sceneBits := SourceMachine.program.clockedOutput 0 4 SourceMachine.programClock

def sceneTransduction : Cook.Complexity.Transduction sceneBits :=
  SourceMachine.program.clockedTransduction 0 4 SourceMachine.programClock

theorem sceneBits_encodeTables {n : Nat} (t : AdjacencyTables (n+1)) :
    sceneBits (encodeTables t) = graphScene t := by
  obtain ⟨m,run,output⟩ := SourceMachine.program_run t
  exact (SourceMachine.program.clockedOutput_eq 0 4 SourceMachine.programClock run).trans output

end DiceReduction.GraphBit