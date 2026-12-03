import DiceReduction.FormulaLayoutMachineRows

namespace DiceReduction.FormulaLayoutBit.Machine
open Word Query Encoding Plesnik Plesnik.Layout GraphBit GraphBit.Symbolic Plane.BitCompiler

def Cubic (rs : List (List EndCode)) := ∀ row ∈ rs, row.length=3

private theorem rowFields_len (row : List EndCode) : (rowFields row).length=3*row.length := by
  induction row <;> simp [rowFields,endFields,Nat.mul_succ,Nat.add_comm] at * <;> omega

private theorem rowsFields_len (rs : List (List EndCode)) (h : Cubic rs) : (rowsFields rs).length=9*rs.length := by
  induction rs with
  | nil => rfl
  | cons row rs ih =>
    have hr := h row (by simp)
    have hh := ih (fun a ha => h a (by simp [ha]))
    simp [rowsFields,List.flatMap_cons,rowFields_len,hr,Nat.mul_succ,Nat.add_comm] at * <;> omega

private theorem cubes_at (rs : List (List EndCode)) (h : Cubic rs) (i : Nat) (hi : i<rs.length)
    (q : Nat) (hq : q<9) : (rowsFields rs)[9*i+q]?=(rowFields rs[i])[q]? := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons row rs ih =>
    have hr := h row (by simp)
    have hs : Cubic rs := fun a ha => h a (by simp [ha])
    cases i with
    | zero => simp [rowsFields,List.getElem?_append,rowFields_len,hr,hq]
    | succ i =>
      have hh : i<rs.length := by simpa using hi
      have eq := ih hs i hh
      simp only [rowsFields] at eq
      simp [rowsFields,List.getElem?_append,rowFields_len,hr,show ¬9*(i+1)+q<9 by omega,
        show 9*(i+1)+q-9=9*i+q by omega,eq]

def cellW (src i : Word n) (q : Nat) := entry src ((repeatW 9 i).app (num q))

private theorem val_cellW (src i : Word n) (v : Args n) (rs : List (List EndCode)) (h : Cubic rs)
    (hv : src.eval v=packList (rowsFields rs)) (hi : val i v<rs.length) (q : Nat) (hq : q<9) :
    val (cellW src i q) v=(rowFields rs[val i v])[q]?.getD 0 := by
  rw [cellW,val_entry _ _ _ _ hv,val_app,val_repeatW,val_num,cubes_at rs h _ hi q hq]

private theorem zeros_pack (xs : List Nat) : (packList xs).count false=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht : (ones x).count false=0 := by induction x <;> simp_all [ones,List.replicate_succ,List.count_cons]
    change ((ones x++[false])++packList xs).count false=_
    simp [List.count_append,ht,ih]

def rowCountW (src : Word n) := divW (zeros src) 9

private theorem val_rowCountW (src : Word n) (v : Args n) (rs : List (List EndCode)) (h : Cubic rs)
    (hv : src.eval v=packList (rowsFields rs)) : val (rowCountW src) v=rs.length := by
  rw [rowCountW,val_divW _ _ (by decide)]
  change ((zeros src).eval v).length/9=_
  rw [eval_zeros,hv,zeros_pack,rowsFields_len _ h]
  simp

private def mark (enc : A→Bits) (a : A) : Bits := true::enc a

private theorem encodeList_eq (enc : A→Bits) (ls : List A) :
    encodeList enc ls=ls.flatMap (mark enc)++[false] := by
  induction ls <;> simp_all [encodeList,mark,List.append_assoc]

private def dictRowW (src i : Word n) := writeList [0,3,6] fun j =>
  ((Word.bits [true]).app (unaryWord (cellW src i j))).app (unaryWord i)

private theorem cubic_shape {row : List A} (hr : row.length=3) : ∃ a b c, row=[a,b,c] := by
  match row with
  | [a,b,c] => exact ⟨a,b,c,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hr

private theorem eval_dictRowW (src i : Word n) (v : Args n) (rs : List (List EndCode)) (h : Cubic rs)
    (hv : src.eval v=packList (rowsFields rs)) (hi : val i v<rs.length) :
    (dictRowW src i).eval v=(rs[val i v].map (fun e => (e.key,val i v))).flatMap (mark encodeEntry) := by
  have hh := val_cellW src i v rs h hv hi
  obtain ⟨a,b,c,eq⟩ := cubic_shape (h _ (List.getElem_mem ..))
  rw [eq] at hh ⊢
  simp only [dictRowW,eval_writeList,eval,eval_unary]
  change [0,3,6].flatMap (fun j => ([true]++unary (val (cellW src i j) v))++unary (val i v))=_
  simp [hh,mark,rowFields,endFields,encodeEntry,List.append_assoc]

private def chooseBit (p : Word n) (f : Bool → Word n) := p.test (num 0) (f false) (f true)

private theorem eval_chooseBit (p : Word n) (f : Bool→Word n) (v : Args n) (b : Bool) (h : val p v=b.toNat) :
    (chooseBit p f).eval v=(f b).eval v := by cases b <;> simp [chooseBit,eval_test',h]

private def compiledPiece (src i : Word n) : Piece → Word n
  | .bit b => .bits [true,false,b]
  | .neighbor k => (Word.bits [true,true]).app (unaryWord (cellW src i (3*k+1)))

private def fanRowW (src i : Word n) := chooseBit (cellW src i 2) fun a =>
  chooseBit (cellW src i 5) fun b => chooseBit (cellW src i 8) fun c =>
    writeList (Ribbon.fans (fun k : Nat => if k=0 then a else if k=1 then b else c) id [0,1,2]) (compiledPiece src i)

private theorem eval_fanRowW (src i : Word n) (v : Args n) (rs : List (List EndCode)) (h : Cubic rs)
    (hv : src.eval v=packList (rowsFields rs)) (hi : val i v<rs.length) :
    (fanRowW src i).eval v=(Ribbon.fans EndCode.outgoing EndCode.mateKey rs[val i v]).flatMap (mark encodePiece) := by
  have hh := val_cellW src i v rs h hv hi
  obtain ⟨a,b,c,eq⟩ := cubic_shape (h _ (List.getElem_mem ..))
  rw [eq] at hh ⊢
  have hA : val (cellW src i 2) v=a.outgoing.toNat := hh 2 (by decide)
  have hB : val (cellW src i 5) v=b.outgoing.toNat := hh 5 (by decide)
  have hC : val (cellW src i 8) v=c.outgoing.toNat := hh 8 (by decide)
  rw [fanRowW,eval_chooseBit _ _ _ _ hA,eval_chooseBit _ _ _ _ hB,eval_chooseBit _ _ _ _ hC]
  have hX : (compiledPiece src i (.neighbor 0)).eval v=mark encodePiece (.neighbor a.mateKey) := by
    change [true,true]++(unaryWord (cellW src i 1)).eval v=_
    rw [eval_unary,show ((cellW src i 1).eval v).length=a.mateKey from hh 1 (by decide)]
    rfl
  have hY : (compiledPiece src i (.neighbor 1)).eval v=mark encodePiece (.neighbor b.mateKey) := by
    change [true,true]++(unaryWord (cellW src i 4)).eval v=_
    rw [eval_unary,show ((cellW src i 4).eval v).length=b.mateKey from hh 4 (by decide)]
    rfl
  have hZ : (compiledPiece src i (.neighbor 2)).eval v=mark encodePiece (.neighbor c.mateKey) := by
    change [true,true]++(unaryWord (cellW src i 7)).eval v=_
    rw [eval_unary,show ((cellW src i 7).eval v).length=c.mateKey from hh 7 (by decide)]
    rfl
  have bit (b : Bool) : (compiledPiece src i (.bit b)).eval v=mark encodePiece (.bit b) := rfl
  cases ha : a.outgoing <;> cases hb : b.outgoing <;> cases hc : c.outgoing <;>
    simp [eval_writeList,Ribbon.fans,Ribbon.fan,ha,hb,hc,hX,hY,hZ,bit,List.append_assoc]

def ribbonW (src : Word n) :=
  let rows := rowCountW src
  let dict := (range rows (dictRowW src.wk z)).app endBit
  let header := (range rows (.bits [true,false,true])).app (.bits [true,false,false])
  dict.app ((header.app (range rows (fanRowW src.wk z))).app endBit)

theorem eval_ribbonW (src : Word n) (v : Args n) (rs : List (List EndCode)) (h : Cubic rs)
    (hv : src.eval v=packList (rowsFields rs)) : (ribbonW src).eval v=ribbonOfRows rs := by
  have hc := val_rowCountW src v rs h hv
  change ((rowCountW src).eval v).length=rs.length at hc
  have dict := rangeZip rs 0 (fun i => (dictRowW src.wk z).eval (cons (ones i) v))
    (fun row i => (row.map (fun e => (e.key,i))).flatMap (mark encodeEntry)) (by
      intro i hi
      simpa using eval_dictRowW src.wk z (cons (ones i) v) rs h (by simpa using hv) (by simpa using hi))
  have fan := rangeZip rs 0 (fun i => (fanRowW src.wk z).eval (cons (ones i) v))
    (fun row _ => (Ribbon.fans EndCode.outgoing EndCode.mateKey row).flatMap (mark encodePiece)) (by
      intro i hi
      simpa using eval_fanRowW src.wk z (cons (ones i) v) rs h (by simpa using hv) (by simpa using hi))
  have fh : (rs.zipIdx.flatMap (fun (row,_) => (Ribbon.fans EndCode.outgoing EndCode.mateKey row).flatMap (mark encodePiece)))=
      rs.flatMap (fun row => (Ribbon.fans EndCode.outgoing EndCode.mateKey row).flatMap (mark encodePiece)) := by
    simpa only [List.flatMap_map,Function.comp_def] using congrArg
      (List.flatMap (fun row => (Ribbon.fans EndCode.outgoing EndCode.mateKey row).flatMap (mark encodePiece)))
        (List.zipIdx_map_fst (l:=rs) (i:=0))
  have header (j : Nat) : (List.range' 0 j).flatMap (fun _ => [true,false,true])=
      (List.replicate j true).flatMap (fun b => mark encodePiece (.bit b)) := by
    rw [← List.range_eq_range']
    induction j <;> simp_all [List.range_succ,List.flatMap_append,List.replicate_succ',mark,encodePiece]
  simp only [ribbonW,eval,eval_range,hc,List.range_eq_range',dict,fan,fh,header,ribbonOfRows,pack,encodeList_eq,
    List.flatMap_append,List.flatMap_assoc,List.flatMap_map,Function.comp_def,unary,List.map_append,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,mark,encodePiece,List.append_nil,List.append_assoc]

end DiceReduction.FormulaLayoutBit.Machine