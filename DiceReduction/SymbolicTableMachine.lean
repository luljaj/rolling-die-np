import DiceReduction.SymbolicTable

namespace DiceReduction.GraphBit.Symbolic
open Cook Cook.Bit Cook.Bit.DRoutine Encoding Plane.BitCompiler
open Cook.Bit.PolyStage (popUnaryTo within_popUnaryTo)

private structure Store where
  cursor : Bits := []
  dict : Bits := []
  scan : Bits := []
  key : Bits := []
  candidate : Bits := []
  value : Bits := []
  output : Bits := []

private def bank (s : Store) : Mem 10 := fun i => match i.val with
  | 0 => s.cursor
  | 1 => s.dict
  | 2 => s.scan
  | 3 => s.key
  | 4 => s.candidate
  | 5 => s.value
  | 6 => s.output
  | _ => []

@[local simp] private theorem set_cursor (s : Store) (x : Bits) :
    mset (bank s) (0 : Fin 10) x = bank {s with cursor := x} := by
  funext ⟨j,hj⟩
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _+10 => omega

@[local simp] private theorem set_dict (s : Store) (x : Bits) :
    mset (bank s) (1 : Fin 10) x = bank {s with dict := x} := by
  funext ⟨j,hj⟩
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _+10 => omega

@[local simp] private theorem set_scan (s : Store) (x : Bits) :
    mset (bank s) (2 : Fin 10) x = bank {s with scan := x} := by
  funext ⟨j,hj⟩
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _+10 => omega

@[local simp] private theorem set_key (s : Store) (x : Bits) :
    mset (bank s) (3 : Fin 10) x = bank {s with key := x} := by
  funext ⟨j,hj⟩
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _+10 => omega

@[local simp] private theorem set_candidate (s : Store) (x : Bits) :
    mset (bank s) (4 : Fin 10) x = bank {s with candidate := x} := by
  funext ⟨j,hj⟩
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _+10 => omega

@[local simp] private theorem set_value (s : Store) (x : Bits) :
    mset (bank s) (5 : Fin 10) x = bank {s with value := x} := by
  funext ⟨j,hj⟩
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _+10 => omega

@[local simp] private theorem set_output (s : Store) (x : Bits) :
    mset (bank s) (6 : Fin 10) x = bank {s with output := x} := by
  funext ⟨j,hj⟩
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _+10 => omega

private abbrev ticks (n : Nat) := List.replicate n true

/-- Read an entry and append its unary value only if its key is the search key. -/
private def onEqual : Bool → DRoutine 10 Unit
  | true => seq (moveAll 5 6) (push 6 false)
  | false => clearStack 5

private def entryCode : DRoutine 10 Unit :=
  seq (popUnaryTo 2 4) (seq (popUnaryTo 2 5)
    (bind (eqLen 3 4 7 8) (fun b => seq (onEqual b) (clearStack 4))))

private theorem entry_run (s : Store) (q a v : Nat) (rest : Bits)
    (hq : s.key = ticks q) (hs : s.scan = encodeEntry (a,v) ++ rest)
    (ha : s.candidate = []) (hv : s.value = []) :
    entryCode.Within (bank s) (20*(a+v+q+1)+20) ()
      (bank {s with scan:=rest, output:=(if a=q then (unary v).reverse else []) ++ s.output}) := by
  let u : Store := {s with scan:=unary v ++ rest,candidate:=ticks a}
  let z : Store := {u with scan:=rest,value:=ticks v}
  have p1 := within_popUnaryTo (src:=(2:Fin 10)) (dst:=4) (by decide) a (unary v ++ rest)
    (bank s) (by change s.scan = _; simpa [encodeEntry,unary,List.append_assoc] using hs)
  change (popUnaryTo 2 4).Within (bank s) _ () (mset (mset (bank s) 2 _) 4 (ticks a ++ s.candidate)) at p1
  simp only [ha,List.append_nil,set_scan,set_candidate] at p1
  have p2 := within_popUnaryTo (src:=(2:Fin 10)) (dst:=5) (by decide) v rest (bank u)
    (by change unary v ++ rest = _; simp [unary,List.append_assoc])
  change (popUnaryTo 2 5).Within (bank u) _ () (mset (mset (bank u) 2 _) 5 (ticks v ++ s.value)) at p2
  simp only [hv,List.append_nil,set_scan,set_value] at p2
  have eqTest := within_eqLen (s1:=(3:Fin 10)) (s2:=4) (tmp1:=7) (tmp2:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bank z) rfl rfl
  change (eqLen 3 4 7 8).Within (bank z) (11*s.key.length+11)
    (decide (s.key.length=(ticks a).length)) (bank z) at eqTest
  simp only [hq,List.length_replicate] at eqTest
  by_cases equal : a=q
  · subst a
    simp only [decide_true,if_true] at eqTest ⊢
    have send := within_moveAll (src:=(5:Fin 10)) (dst:=6) (by decide) (bank z)
    change (moveAll 5 6).Within (bank z) (3*(ticks v).length+2) ()
      (mset (mset (bank z) 5 []) 6 ((ticks v).reverse ++ s.output)) at send
    simp only [List.length_replicate,List.reverse_replicate,set_value,set_output] at send
    let sent := {z with value:=[],output:=ticks v ++ s.output}
    have zero := within_push (6:Fin 10) false (bank sent)
    change (push 6 false).Within (bank sent) 1 () (mset (bank sent) 6 (false :: ticks v ++ s.output)) at zero
    simp only [set_output] at zero
    let doneOut := {sent with output:=false :: ticks v ++ s.output}
    have clean := within_clearStack (4:Fin 10) (bank doneOut)
    change (clearStack 4).Within (bank doneOut) (3*(ticks q).length+2) () _ at clean
    simp only [List.length_replicate,set_candidate] at clean
    have run := p1.seq (p2.seq (Within.bind (f:=fun b => seq (onEqual b) (clearStack 4))
      eqTest ((send.seq zero).seq clean)))
    simpa only [entryCode,u,z,doneOut,sent,ha,hv,unary,List.reverse_append,List.reverse_replicate,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.singleton_append,
      List.append_assoc] using run.mono (show _ ≤ 20*(q+v+q+1)+20 by omega)
  · simp only [equal,if_false,List.nil_append]
    simp only [Ne.symm equal,decide_false] at eqTest
    have discard := within_clearStack (5:Fin 10) (bank z)
    change (clearStack 5).Within (bank z) (3*(ticks v).length+2) () _ at discard
    simp only [List.length_replicate,set_value] at discard
    have clean := within_clearStack (4:Fin 10) (bank {z with value:=[]})
    change (clearStack 4).Within _ (3*(ticks a).length+2) () _ at clean
    simp only [List.length_replicate,set_candidate] at clean
    have run := p1.seq (p2.seq (Within.bind (f:=fun b => seq (onEqual b) (clearStack 4))
      eqTest (discard.seq clean)))
    simpa only [entryCode,u,z,ha,hv] using run.mono (show _ ≤ 20*(a+v+q+1)+20 by omega)

private def search := seq (copyAll 1 2 7) (eachRecord (2 : Fin 10) entryCode)

private theorem search_run (cur : Bits) (dict : List Entry) (q : Nat) (out : Bits) (cap : Nat)
    (hd : (encodeList encodeEntry dict).length ≤ cap) (hq : q ≤ cap) :
    search.Within (bank {cursor:=cur,dict:=encodeList encodeEntry dict,key:=ticks q,output:=out})
      ((cap+1)*(60*cap+80)) ()
      (bank {cursor:=cur,dict:=encodeList encodeEntry dict,key:=ticks q,output:=(valuesAt q dict).reverse ++ out}) := by
  let ds := encodeList encodeEntry dict
  let m := fun xs o => bank {cursor:=cur,dict:=ds,scan:=xs,key:=ticks q,output:=o}
  let val := fun kv : Entry => if kv.1 = q then unary kv.2 else []
  have walk := eachRecord_run (2:Fin 10) entryCode encodeEntry m (fun _ _ => rfl)
    (fun x o y => set_scan _ y) (fun o kv => (val kv).reverse ++ o) dict (60*cap+40) (by
      rintro ⟨a,v⟩ mem rest acc
      have size := Nat.le_trans (entry_length_le encodeEntry mem) hd
      simp only [encodeEntry,List.length_append,BoardBit.unary_length] at size
      have rr := entry_run {cursor:=cur,dict:=ds,scan:=encodeEntry (a,v) ++ rest,key:=ticks q,output:=acc} q a v rest rfl rfl rfl rfl
      by_cases eq : a=q <;> simpa [val,m,eq] using rr.mono (show _ ≤ 60*cap+40 by omega)) [] out
  rw [foldOutput val, List.append_nil] at walk
  have cp := within_copyAll (src:=(1:Fin 10)) (dst:=2) (tmp:=7) (by decide) (by decide)
    (by decide) (m [] out) rfl
  change (copyAll 1 2 7).Within _ (7*ds.length+4) () (mset _ 2 (ds++[])) at cp
  simp only [List.append_nil,m,set_scan] at cp
  have all := cp.seq walk
  refine all.mono ?_
  have len := Nat.le_trans (encodeList_length_le encodeEntry dict) hd
  have le := Nat.mul_le_mul_right (60*cap+40+2) len
  dsimp only [ds] at *
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at le ⊢
  omega

private def emitKind : Option Bool → DRoutine 10 Unit
  | some true => seq (popUnaryTo 0 3) (seq search (clearStack 3))
  | _ => bind (pop 0) fun b => push 6 (b.getD false)

private def pieceCode := bind (pop (0 : Fin 10)) emitKind

private theorem piece_run (dict : List Entry) (p : Piece) (rest out : Bits) (cap : Nat)
    (hd : (encodeList encodeEntry dict).length ≤ cap) (hp : (encodePiece p).length ≤ cap) :
    pieceCode.Within (bank {cursor:=encodePiece p ++ rest,dict:=encodeList encodeEntry dict,output:=out})
      ((cap+1)*(60*cap+90)) ()
      (bank {cursor:=rest,dict:=encodeList encodeEntry dict,output:=(renderPiece dict p).reverse ++ out}) := by
  let ds := encodeList encodeEntry dict
  let m := fun x o => bank {cursor:=x,dict:=ds,output:=o}
  cases p with
  | bit b =>
    have head := within_pop_cons (0 : Fin 10) (m:=m (false::b::rest) out) (b:=false) (bs:=b::rest) rfl
    have read := within_pop_cons (0 : Fin 10) (m:=m (b::rest) out) (b:=b) (bs:=rest) rfl
    have write := within_push (6 : Fin 10) b (m rest out)
    simp only [m,set_cursor,set_output] at head read write
    have result := Within.bind (f:=emitKind) head
      (Within.bind (f:=fun r : Option Bool => push 6 (r.getD false)) read write)
    exact result.mono (by rw [Nat.succ_mul]; omega)
  | neighbor q =>
    have head := within_pop_cons (0:Fin 10) (m:=m (true::(unary q++rest)) out)
      (b:=true) (bs:=unary q++rest) rfl
    simp only [m,set_cursor] at head
    have key := within_popUnaryTo (src:=(0:Fin 10)) (dst:=3) (by decide) q rest (m (unary q++rest) out)
      (by change unary q ++ rest = _; simp [unary,List.append_assoc])
    change (popUnaryTo 0 3).Within _ _ () (mset (mset _ 0 rest) 3 (ticks q ++ [])) at key
    simp only [m,set_cursor,set_key,List.append_nil] at key
    have qq : q ≤ cap := by simp [encodePiece,BoardBit.unary_length] at hp; omega
    have look := search_run rest dict q out cap hd qq
    let acc := (valuesAt q dict).reverse ++ out
    have clear := within_clearStack (3:Fin 10)
      (bank {cursor:=rest,dict:=ds,key:=ticks q,output:=acc})
    change (clearStack 3).Within _ (3*(ticks q).length+2) () _ at clear
    simp only [set_key,List.length_replicate] at clear
    have result := Within.bind (f:=emitKind) head (key.seq (look.seq clear))
    exact result.mono (by simp only [Nat.succ_mul,Nat.mul_add]; omega)

private def dictScanner : Scanner (0 : Fin 10) 2 (encodeList encodeEntry) :=
  Scanner.list (by decide) (Scanner.cat (by decide)
    (Scanner.nat 0 2 (by decide)) (Scanner.nat 0 2 (by decide)))

private def program : DRoutine 10 Unit :=
  seq (moveAll 9 0) (seq dictScanner.code (seq (moveAll 2 1) (eachRecord 0 pieceCode)))

private def budget : Polynomial :=
  let move := Polynomial.add (.mul (.constant 3) .input) (.constant 2)
  let scan := Polynomial.mul (.constant dictScanner.rate) (.add .input (.constant 1))
  let one := Polynomial.mul (.add .input (.constant 1)) (.add (.mul (.constant 60) .input) (.constant 90))
  let rows := Polynomial.add (.mul .input (.add one (.constant 2))) (.constant 2)
  .add move (.add scan (.add move rows))

def resolve := program.clockedOutput 9 6 budget

/-- Resolve a stream of symbolic neighbor references with a real finite one-tape
machine. A lookup emits the matching dictionary values in source order. -/
def resolveTransduction : Complexity.Transduction resolve := program.clockedTransduction 9 6 budget

theorem resolve_pack (dict : List Entry) (ps : List Piece) :
    resolve (pack dict ps) = ps.flatMap (renderPiece dict) := by
  let ds := encodeList encodeEntry dict
  let qs := encodeList encodePiece ps
  let raw := pack dict ps
  let cap := raw.length
  have hd : ds.length ≤ cap := by simp [cap,raw,pack,ds]
  have hp : qs.length ≤ cap := by simp [cap,raw,pack,qs]
  let m := fun x o => bank {cursor:=x,dict:=ds,output:=o}
  have pieces := eachRecord_run (0:Fin 10) pieceCode encodePiece m (fun _ _ => rfl)
    (fun x o y => set_cursor _ y) (fun acc p => (renderPiece dict p).reverse ++ acc)
    ps ((cap+1)*(60*cap+90)) (fun p mem tail out =>
      piece_run dict p tail out cap hd (Nat.le_trans (entry_length_le encodePiece mem) hp)) [] []
  rw [foldOutput,List.append_nil,List.append_nil] at pieces
  have rev := within_moveAll (src:=(9:Fin 10)) (dst:=0) (by decide) (initMem 9 raw)
  have input : mset (mset (initMem (9:Fin 10) raw) 9 []) 0 raw = bank {cursor:=raw} := by
    funext ⟨j,hj⟩
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
    | _+10 => omega
  simp only [initMem_self,List.reverse_reverse,List.length_reverse,
    initMem_ne (show (0:Fin 10)≠9 by decide),List.append_nil,input] at rev
  have scan := dictScanner.run dict qs (bank {cursor:=raw}) rfl
  change dictScanner.code.Within _ (dictScanner.rate*(ds.length+1)) ()
    (mset (mset _ 0 qs) 2 (ds.reverse ++ [])) at scan
  simp only [List.append_nil,set_cursor,set_scan] at scan
  have mv := within_moveAll (src:=(2:Fin 10)) (dst:=1) (by decide)
    (bank {cursor:=qs,scan:=ds.reverse})
  change (moveAll 2 1).Within _ (3*ds.reverse.length+2) () (mset (mset _ 2 []) 1 (ds.reverse.reverse ++ [])) at mv
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,set_scan,set_dict] at mv
  have all := rev.seq (scan.seq (mv.seq pieces))
  have le : 3*cap + 2 + (dictScanner.rate*(ds.length+1) + (3*ds.length+2+
      (ps.length*((cap+1)*(60*cap+90)+2)+2))) ≤ budget.eval cap := by
    have n := Nat.le_trans (encodeList_length_le encodePiece ps) hp
    have rows := Nat.mul_le_mul_right ((cap+1)*(60*cap+90)+2) n
    have sc := Nat.mul_le_mul_left dictScanner.rate (Nat.add_le_add_right hd 1)
    simp only [budget,Polynomial.eval]
    omega
  have checked := program.clockedOutput_eq 9 6 budget (all.mono le)
  simpa [resolve,m,bank] using checked

end DiceReduction.GraphBit.Symbolic
