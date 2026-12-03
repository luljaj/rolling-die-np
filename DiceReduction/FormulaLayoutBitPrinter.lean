import DiceReduction.FormulaLayoutBitRanks
import DiceReduction.FormulaLayoutMachineWords

namespace DiceReduction.FormulaLayoutBit.Printer
open Query Word Machine Encoding Plesnik.SlotGraph

def marked (h : HubRecord) := true :: encodeHub h

def serpentW (width j i : Word t) :=
  (times j width).app ((modW j 2).test (num 0) (minusW (minusW width (num 1)) i) i)

def relayW (m j i : Word t) := (repeatW 24 m).app (repeatW 2 (serpentW (repeatW 3 m) j i))

def westW (m j i : Word t) := j.test (num 0) (repeatW 8 i) (relayW m (minusW j (num 1)) i)

@[simp] theorem val_serpent (width j i : Word t) (v : Args t) :
    val (serpentW width j i) v=serpentRank (val width v) (val j v) (val i v) := by
  simp [serpentW,serpentRank,val_modW _ _ (by decide : 0<2)]

@[simp] theorem val_relay (m j i : Word t) (v : Args t) :
    val (relayW m j i) v=relaySource (val m v) (val j v) (val i v) := by simp [relayW,relaySource]

@[simp] theorem val_west (m j i : Word t) (v : Args t) :
    val (westW m j i) v=westSource (val m v) (val j v) (val i v) := by simp [westW,westSource]

def tagW (p : Word t) (s : Bool) := (unaryWord p).app (.bits [s])
def spanW (m j w e : Word t) (flip : Bool) :=
  let old := tagW (westW m j w) false
  let newTag := tagW (relayW m j e) true
  if flip then newTag.app old else old.app newTag

@[simp] theorem eval_tag (p : Word t) (s : Bool) (v : Args t) :
    (tagW p s).eval v=encodeTag (val p v,s) := by simp [tagW,eval,encodeTag]

theorem eval_span (m j w e : Word t) (flip : Bool) (v : Args t) :
    (spanW m j w e flip).eval v=
      let c := spanAt (val m v) (val j v) (val w v) (val e v)
      encodeCoupling (if flip then c.swap else c) := by
  cases flip <;> simp [spanW,eval,encodeCoupling,spanAt]

def evenCase (j yes no : Word t) := (modW j 2).test (num 0) yes no
@[simp] theorem eval_even (j yes no : Word t) (v : Args t) :
    (evenCase j yes no).eval v=if val j v%2=0 then yes.eval v else no.eval v := by
  change (if val (modW j 2) v=val (num 0) v then _ else _)=_
  simp [val_modW _ _ (by decide : 0<2)]

def writeSingle (m j i : Word t) :=
  (evenCase j (.bits [true,true,false]) (.bits [true,false,false])).app (spanW m j i i false)

def writeCross (m j i : Word t) :=
  let next := i.app (num 1)
  let low := spanW m j i next false
  let high := spanW m j next i
  evenCase j (((Word.bits [true,true,true]).app low).app (high true))
    (((Word.bits [true,false,true]).app low).app (high false))

@[simp] theorem eval_single (m j i : Word t) (v : Args t) :
    (writeSingle m j i).eval v=marked (singleAt (val m v) (val j v) (val i v)) := by
  by_cases h : val j v%2=0 <;> simp [writeSingle,eval,eval_span,singleAt,marked,encodeHub,h]

@[simp] theorem eval_cross (m j i : Word t) (v : Args t) :
    (writeCross m j i).eval v=marked (crossingAt (val m v) (val j v) (val i v)) := by
  by_cases h : val j v%2=0 <;>
    simp [writeCross,eval,eval_span,crossingAt,marked,encodeHub,h,List.append_assoc]

def cellW (m j k i : Word t) :=
  i.test k (writeCross m j i) (i.test (k.app (num 1)) (.bits []) (writeSingle m j i))

@[simp] theorem eval_cell (m j k i : Word t) (v : Args t) :
    (cellW m j k i).eval v=(rankCell (val m v) (val j v) (val k v) (val i v)).flatMap marked := by
  by_cases h : val i v=val k v <;> by_cases e : val i v=val k v+1 <;> simp [cellW,eval,rankCell,h,e]

def slabW (m j sched : Word t) :=
  let width := repeatW 3 m
  let k := ltCase j (countFields sched) (nth sched j) width
  range width (cellW m.wk j.wk k.wk z)

theorem eval_slab {s : Word t} (m j : Word t) (v : Args t) (sched : List Nat)
    (hs : s.eval v=packList sched) :
    (slabW m j s).eval v=(numericSlab (val m v) (val j v) sched).flatMap marked := by
  have hk : val (ltCase j (countFields s) (nth s j) (repeatW 3 m)) v =
      sched[val j v]?.getD (3*val m v) := by
    have count : val (countFields s) v=sched.length := by simp [val,eval_countFields _ _ hs]
    have atJ : val (nth s j) v=sched[val j v]?.getD 0 := by simp [val,eval_nth _ _ _ hs]
    by_cases h : val j v<sched.length
    · simp [val_ltCase,count,h,atJ,List.getElem?_eq_getElem]
    · simp [val_ltCase,count,h,List.getElem?_eq_none (Nat.le_of_not_gt h)]
  unfold slabW numericSlab
  rw [eval_range,List.flatMap_assoc]
  simp only [val_repeatW,eval_cell,val_wk,val_z,hk]

def fanW (m c rank key : Word n) :=
  let base := repeatW 24 m
  let width := repeatW 3 m
  let old := base.app (repeatW 2 ((times (minusW c (num 1)) width).app rank))
  let newTag := (base.app (repeatW 2 (times c width))).app (repeatW 2 key)
  ((Word.bits [true,false,false]).app (tagW old false)).app (tagW newTag true)

@[simp] theorem eval_fan (m c rank key : Word n) (v : Args n) :
    (fanW m c rank key).eval v=marked (fanAt (val m v) (val c v) (val rank v) (val key v)) := by
  simp [fanW,eval,marked,fanAt,encodeHub,encodeCoupling]

def fansW (m c ks ord : Word n) :=
  let width := repeatW 3 m
  range width (fanW m.wk c.wk z (nth ks.wk (nth ord.wk (minusW (minusW width.wk (num 1)) z))))

theorem eval_fans {ks ord : Word n} (m c : Word n) (v : Args n) (xs ys : List Nat)
    (hx : ks.eval v=packList xs) (hy : ord.eval v=packList ys) :
    (fansW m c ks ord).eval v=(numericFans (val m v) (val c v) xs ys).flatMap marked := by
  simp only [fansW,eval_range,eval_fan,val_wk,val_z,val_repeatW,numericFans,List.flatMap_map,Function.comp_def]
  apply congrArg (fun f => (List.range (3*val m v)).flatMap f)
  funext i
  have h (p q : Word (n+1)) (zs : List Nat) (hp : p.eval (cons (ones i) v)=packList zs) :
      val (nth p q) (cons (ones i) v)=zs[val q (cons (ones i) v)]?.getD 0 := by simp [val,eval_nth _ _ _ hp]
  simp [h ks.wk _ xs (by simpa using hx),h ord.wk _ ys (by simpa using hy)]

def complementW (m r x : Word n) :=
  let base := ((repeatW 24 m).app (repeatW 2 r)).app (repeatW 4 x)
  ((Word.bits [true,true,false]).app (tagW base false)).app (tagW (base.app (num 2)) false)

@[simp] theorem eval_complement (m r x : Word n) (v : Args n) :
    (complementW m r x).eval v=marked (complementAt (val m v) (val r v) (val x v)) := by
  simp [complementW,eval,marked,complementAt,encodeHub,encodeCoupling]

def colsW (sched : Word n) :=
  let len := countFields sched
  evenCase len (len.app (num 1)) len

theorem val_cols {sched : Word n} (v : Args n) (s : List Nat) (hs : sched.eval v=packList s) :
    val (colsW sched) v=columnsFor s := by
  have hc : val (countFields sched) v=s.length := by simp [val,eval_countFields _ _ hs]
  change val ((modW (countFields sched) 2).test (num 0) _ _) v=_
  simp [hc,val_modW _ _ (by decide : 0<2),columnsFor]

def renderW (m total ks ord sched : Word n) :=
  let c := colsW sched
  let r := times c (repeatW 3 m)
  let header := ((unaryWord m).app (unaryWord r)).app (unaryWord total)
  let slabs := range c (slabW m.wk z sched.wk)
  let fans := fansW m c ks ord
  let vars := range total (complementW m.wk r.wk z)
  (((((header.app slabs).app fans).app vars).app (complementW m r total)).app (.bits [false]))

theorem eval_render {ks ord sched : Word n} (m total : Word n) (v : Args n) (xs ys s : List Nat)
    (hx : ks.eval v=packList xs) (hy : ord.eval v=packList ys) (hs : sched.eval v=packList s) :
    (renderW m total ks ord sched).eval v =
      encodeLayout (val m v) (columnsFor s*(3*val m v)) (val total v) (numericHubs (val m v) (val total v) xs ys s) := by
  have slab (i : Nat) := eval_slab m.wk z (cons (ones i) v) s (s:=sched.wk) (by simpa using hs)
  simp only [val_wk,val_z] at slab
  simp only [renderW,eval,eval_unary,eval_range,slab,eval_fans _ _ _ _ _ hx hy,eval_complement,
    val_wk,val_z,val_times,val_repeatW,val_cols _ _ hs,encodeLayout,numericHubs,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.flatMap_map,List.flatMap_assoc,Function.comp_def,marked,
    List.append_nil,List.append_assoc]
  rfl

end DiceReduction.FormulaLayoutBit.Printer

namespace DiceReduction.FormulaLayoutBit
open Query Word Machine Printer Cook Cook.Bit Encoding Plesnik Plesnik.Layout

def layoutWord (p : Word t) :=
  Word.local (payload p) (Word.local (groupOrder z (leading p.wk))
    (Word.local (scheduleWord z)
      (renderW (divW (countFields (.arg 2)) 3) (divW (leading p.wk.wk.wk) 2) (.arg 2) (.arg 1) z)))

def layoutBits (bs : Bits) :=
  (layoutWord (.arg (0:Fin 1))).eval (fun _ => packBits bs)

def layoutTransduction : Complexity.Transduction layoutBits :=
  packTransduction.seq (layoutWord (.arg (0:Fin 1))).transduction

set_option maxHeartbeats 3500000 in
theorem layoutBits_encode (F : NumberedFormula) :
    layoutBits (encodeFormula F)=layoutOf F.2 := by
  rcases F with ⟨n,F⟩
  let p : Word 1 := .arg 0
  let v : Args 1 := fun _ => packBits (encodeFormula ⟨n,F⟩)
  have hp : p.eval v=unary (2*n)++packList (keys F) := packBits_encode _
  have hh := eval_headNat hp
  have hk := eval_payload hp
  let vk := cons ((payload p).eval v) v
  let group := groupOrder z (leading p.wk)
  have groupEq : group.eval vk=packList ((grouped F).map occurrenceId) := by
    have hg := eval_groupOrder (p:=z) (lim:=leading p.wk) (v:=vk) (keys F) hk
    have hw : (leading p.wk).eval vk=ones (2*n) := by simpa only [vk,eval_leading,eval_wk] using hh
    simpa only [group,hw,List.length_replicate,groupNums_eq] using hg
  let vg := cons (group.eval vk) vk
  have schedEq : (scheduleWord z).eval vg=packList (schedule F) := eval_scheduleWord vg F groupEq
  let vs := cons ((scheduleWord z).eval vg) vg
  have hkeys : (Word.arg (2:Fin 4)).eval vs=packList (keys F) := hk
  have hord : (Word.arg (1:Fin 4)).eval vs=packList ((grouped F).map occurrenceId) := groupEq
  have hsch : (Word.arg (0:Fin 4)).eval vs=packList (schedule F) := schedEq
  have len : (keys F).length=3*F.length := by
    simpa [keys] using congrArg List.length (occurrences_numbered F)
  have mval : val (divW (countFields (.arg 2)) 3) vs=F.length := by
    rw [val_divW _ _ (by decide : 0<3)]
    have hc := congrArg List.length (eval_countFields _ _ hkeys)
    simp only [List.length_replicate,len] at hc
    change ((countFields (.arg (2 : Fin 4))).eval vs).length / 3 = _
    rw [hc];omega
  have bound : val (leading p.wk.wk.wk) vs=2*n := by
    have hw : p.wk.wk.wk.eval vs=p.eval v := by simp [vs,vg,vk]
    simpa only [val,eval_leading,hw,List.length_replicate] using congrArg List.length hh
  have nval : val (divW (leading p.wk.wk.wk) 2) vs=n := by rw [val_divW _ _ (by decide : 0<2),bound];omega
  change (renderW (divW (countFields (.arg 2)) 3) (divW (leading p.wk.wk.wk) 2)
    (.arg 2) (.arg 1) z).eval vs=_
  rw [eval_render _ _ _ _ _ _ hkeys hord hsch,mval,nval]
  simp only [layoutOf,hub_records,relay_count]
  rfl

end DiceReduction.FormulaLayoutBit
