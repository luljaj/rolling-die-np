import DiceReduction.FormulaLayoutMachinePorts

namespace DiceReduction.FormulaLayoutBit.Machine
open Word Query Encoding Plesnik Plesnik.Layout

def endFields (e : EndCode) := [e.key,e.mateKey,e.outgoing.toNat]
def rowFields (r : List EndCode) := r.flatMap endFields
def rowsFields (rs : List (List EndCode)) := rs.flatMap rowFields

def endW (key mate outgoing : Word n) := ((unaryWord key).app (unaryWord mate)).app (unaryWord outgoing)

@[simp] theorem eval_endW (a b c : Word n) (v : Args n) :
    (endW a b c).eval v=packList [val a v,val b v,val c v] := by
  simp [endW,packList,eval_unary,eval,List.append_assoc,val]

def notW (b : Word n) := b.test (num 0) (num 1) (num 0)
def boolW (b : Bool) : Word n := num b.toNat

def pairW (i p : Word n) := ((times (i.app p) (i.app p)).app i)
def stationKeyW (i p : Word n) := (repeatW 3 (pairW i p)).app (num 1)
def hubKeyW (i p : Word n) := (repeatW 3 (pairW i p)).app (num 2)
def spineKeyW (i b : Word n) := repeatW 3 ((repeatW 2 i).app b)

@[simp] theorem val_pairW (i p : Word n) (v : Args n) : val (pairW i p) v=edgePair (val i v) (val p v) := by
  simp [pairW,edgePair]
@[simp] theorem val_stationKeyW (i p : Word n) (v : Args n) : val (stationKeyW i p) v=stationDartKey (val i v) (val p v) := by
  simp [stationKeyW,stationDartKey]
@[simp] theorem val_hubKeyW (i p : Word n) (v : Args n) : val (hubKeyW i p) v=hubDartKey (val i v) (val p v) := by
  simp [hubKeyW,hubDartKey]

def polygonW (i exit e b : Word n) :=
  endW (stationKeyW i ((repeatW 2 e).app b)) (stationKeyW i ((repeatW 2 e).app (notW b)))
    (ltCase e exit (notW b) b)

def clauseW (i : Word n) (e : Nat) (b : Bool) :=
  endW (stationKeyW i (num (2*e+b.toNat))) (stationKeyW i (num (2*e+(!b).toNat))) (boolW (!b))

def hubW (k : Word n) (e : Nat) (b : Bool) :=
  endW (hubKeyW k (num (2*e+b.toNat))) (hubKeyW k (num (2*e+(!b).toNat))) (boolW (!b))

def spineW (size i : Word n) (d : Bool) :=
  let last := minusW size (num 1)
  let next := if d then ltCase i last (i.app (num 1)) (num 0) else i.test (num 0) last (minusW i (num 1))
  endW (spineKeyW i (boolW d)) (spineKeyW next (boolW (!d))) (boolW d)

theorem eval_polygonW (i exit e b : Word n) (v : Args n) (d : Bool) (hb : val b v=d.toNat) :
    (polygonW i exit e b).eval v=packList (endFields (polygonEndCode (val i v) (val exit v) (val e v) d)) := by
  cases d <;> by_cases he : val e v<val exit v <;> simp [polygonW,endFields,polygonEndCode,notW,hb,he]

@[simp] theorem eval_clauseW (i : Word n) (e : Nat) (b : Bool) (v : Args n) :
    (clauseW i e b).eval v=packList (endFields (clauseEndCode (val i v) e b)) := by
  simp [clauseW,clauseEndCode,endFields,boolW]

@[simp] theorem eval_hubW (k : Word n) (e : Nat) (b : Bool) (v : Args n) :
    (hubW k e b).eval v=packList (endFields (hubEndCode (val k v) e b)) := by
  simp [hubW,hubEndCode,endFields,boolW]

@[simp] theorem eval_spineW (size i : Word n) (d : Bool) (v : Args n) :
    (spineW size i d).eval v=packList (endFields (spineEndCode (val size v) (val i v) d)) := by
  cases d <;> simp [spineW,spineEndCode,endFields,spineKeyW,spineDartKey,boolW]

@[simp] theorem eval_polygon_fixed (i exit e : Word n) (b : Bool) (v : Args n) :
    (polygonW i exit e (boolW b)).eval v=packList (endFields (polygonEndCode (val i v) (val exit v) (val e v) b)) :=
  eval_polygonW _ _ _ _ _ _ (val_num ..)

theorem eval_test' (a b c d : Word n) (v : Args n) :
    (a.test b c d).eval v=(if val a v=val b v then c.eval v else d.eval v) := rfl
theorem eval_lt' (a b c d : Word n) (v : Args n) :
    (ltCase a b c d).eval v=(if val a v<val b v then c.eval v else d.eval v) := eval_ltCase ..

def boundaryW (src k : Word n) (p : Nat) :=
  let m := clauses src
  let u := slotW src k (p/2)
  let dest := p%2==1
  let bound := repeatW 24 m
  let ci := divW u 24
  let lit := divW (modW u 24) 8
  let ct := if dest then (num 35).app lit else repeatW 12 lit
  let cb := boolW (!dest)
  let cls := endW (stationKeyW ci ((repeatW 2 ct).app cb))
    (stationKeyW ci ((repeatW 2 ct).app (boolW dest))) (boolW dest)
  let pi := m.app (divW (minusW u bound) 2)
  let top := topW src k
  let up := sideCountW src (num 0) (boolW true) u
  let dn := sideCountW src (num 0) (boolW false) u
  let a := sideCountW src (k.app (num 1)) top u
  let point := top.test (num 0) (minusW ((up.app dn).app (num 1)) a) (a.app (num 1))
  let pol := top.test (boolW dest) (polygonW pi (up.app (num 1)) point (boolW false))
    (polygonW pi (up.app (num 1)) (minusW point (num 1)) (boolW true))
  ltCase u bound cls pol

theorem eval_boundaryW (src k : Word n) (p : Nat) (v : Args n) (hs : List HubRecord)
    (hv : src.eval v=packList (Machine.fields m r count hs)) (hk : val k v<hs.length) :
    (boundaryW src k p).eval v=packList (endFields (layoutBoundaryEnd m hs (val k v) hs[val k v] p)) := by
  let h := hs[val k v]
  let u := slotW src k (p/2)
  have hu : val u v=(((opSlots h.op)[p/2]?).getD (0,false)).1 := val_slotW src k _ v hs hv hk
  have hm : val (clauses src) v=m := val_header src v hs hv 1
  have ht : val (topW src k) v=h.top.toNat := val_topW src k v hs hv hk
  have up := val_sideCountW src (num 0) (boolW true) u v hs hv true (by simp [boolW])
  have dn := val_sideCountW src (num 0) (boolW false) u v hs hv false (by simp [boolW])
  have later := val_sideCountW src (k.app (num 1)) (topW src k) u v hs hv h.top ht
  simp only [val_app,val_num,List.drop_zero] at up dn later
  change _=packList (endFields (layoutBoundaryEnd m hs (val k v) h p))
  unfold boundaryW
  rw [← show u=slotW src k (p/2) from rfl]
  rw [eval_lt']
  simp only [val_repeatW,hm]
  simp only [layoutBoundaryEnd]
  rw [← hu]
  by_cases less : val u v<24*m
  · simp only [less,if_true,eval_endW,val_stationKeyW,val_app,val_num,val_repeatW,val_divW _ 24 (by decide),val_divW _ 8 (by decide),
      val_modW _ 24 (by decide)]
    cases d : (p%2==1) <;> simp [d,endFields,clauseEndCode,boolW,val_divW _ 24 (by decide),val_divW _ 8 (by decide),
      val_modW _ 24 (by decide)]
  · simp only [less,if_false,eval_test',ht,show ∀ b, val (boolW b) v=b.toNat from fun _ => val_num ..]
    cases t : h.top <;> cases d : (p%2==1) <;>
      simp [eval_polygon_fixed,ht,t,hm,val_divW _ 2 (by decide),up,dn,later]

end DiceReduction.FormulaLayoutBit.Machine
