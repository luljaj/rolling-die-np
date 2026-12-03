import DiceReduction.GraphBitTemplates
import DiceReduction.GraphBitContacts

namespace DiceReduction.GraphBit.Template
open Graph Plane Encoding TableRead BitCompiler

def simple (v : Lin) (tag : Nat) : Template.Key := ⟨zero,v,tag⟩
def finger (u v : Lin) (b : Bool) : Template.Key := ⟨u,v,if b then 4 else 3⟩

def ringPieces (keys : List Template.Key) : List Piece :=
  [.word [true]] ++ keys.flatMap (fun k => [.word [true],.key k]) ++ [.word [false]]

def diskPieces (kind : BoxKind) (ks : List Template.Key) : List Piece :=
  [.word (true :: encodeKind kind)] ++ ks.flatMap (fun k => [.word [false],.key k,.word [true],.key k])

def rootKeys : List Template.Key := [simple zero 0,simple zero 2]
def mainMark := simple (plusOne .index) 0
def proxyMark := simple (register .index) 1

/-- Emit an incoming main or proxy ring, using the local fan in registers
8 and 9 for an original vertex. The cut's bridge vertices have one finger. -/
def ringKeys (proxy last bridge two : Bool) : List Template.Key :=
  let mark := if proxy then proxyMark else mainMark
  let roots := if !proxy && !last then [simple (plusOne .index) 2] else []
  let u := if bridge then Var.left else Var.first
  [mark] ++ roots ++ [finger (register u) (register .left) (!proxy)] ++
    (if two then [finger (register .extra) (register .left) proxy] else [])

def boxKeys (bridge two : Bool) : List Template.Key :=
  let u := register .index
  let v := if bridge then u else register .first
  let w := register .extra
  (if two then [finger u w false,finger u w true] else []) ++
    [simple u 2,finger u v false,finger u v true]

def values (radix index left first extra : Nat) : Var → Nat
  | .radix => radix | .index => index | .left => left | .first => first | .extra => extra

theorem ringPieces_bits (a : Var → Nat) (keys : List Template.Key) :
    (ringPieces keys).flatMap (Piece.bits a) = true :: encodeList unary (keys.map (Key.val a)) := by
  have aux (xs : List Template.Key) :
      ((xs.flatMap (fun k => [Piece.word [true],Piece.key k])).flatMap (Piece.bits a)) ++ [false] =
        encodeList unary (xs.map (Key.val a)) := by
    induction xs with
    | nil => rfl
    | cons k ks ih => simp [Piece.bits,encodeList,List.append_assoc,ih]
  simpa [ringPieces,Piece.bits,List.append_assoc] using congrArg (true :: ·) (aux keys)

def contactsToKeys (codes : List Nat) : List BitCompiler.Key :=
  codes.flatMap fun c => [(false,c),(true,c)]

theorem diskPieces_bits (a : Var → Nat) (kind : BoxKind) (keys : List Template.Key) :
    (diskPieces kind keys).flatMap (Piece.bits a) =
      true :: (encodeKind kind ++ (contactsToKeys (keys.map (Key.val a))).flatMap encodeKey) := by
  have aux (xs : List Template.Key) :
      ((xs.flatMap fun k => [Piece.word [false],Piece.key k,Piece.word [true],Piece.key k]).flatMap (Piece.bits a)) =
        (contactsToKeys (xs.map (Key.val a))).flatMap encodeKey := by
    induction xs with
    | nil => rfl
    | cons k ks ih => simpa [contactsToKeys,Piece.bits,encodeKey,List.append_assoc] using ih
  simp [diskPieces,Piece.bits,aux]

private theorem key_arrow {n : Nat} (i : Incidence n) (u v : Fin n) (mem : u ∈ (i.incoming v).list) (b : Bool) :
    contactKey i ((i.arrow u v).finger b) = edgeKey n u.val (n-1-v.val) b := by
  have eqv := (i.outgoing u).index_value ((i.arcs u v).mpr mem)
  simp [Incidence.arrow,Arrow.finger,contactKey,eqv]

private theorem main_source {n : Nat} (i : Incidence (n+1)) :
    (i.fan.ring (.main 0)).map (contactKey i) = [0,2] := by
  simp [Fan.ring,inFan,outFan,contactKey]

private theorem fan_keys {n : Nat} (i : Incidence n) (j : Fin n) (proxy : Bool) :
    ((if proxy then i.fan.proxyContacts j else i.fan.mainContacts j).map (contactKey i)) =
      edgeKey n (i.incoming j).first.val (n-1-j.val) (!proxy) ::
      (i.incoming j).extra.toList.map (fun z => edgeKey n z.val (n-1-j.val) proxy) := by
  have near := key_arrow i (i.incoming j).first j (i.near_mem j)
  cases he : (i.incoming j).extra with
  | none =>
    cases proxy <;> simp [Fan.proxyContacts,Fan.mainContacts,Incidence.fan,he,near]
  | some z =>
    have far := key_arrow i z j (i.far_mem he)
    cases proxy <;> simp [Fan.proxyContacts,Fan.mainContacts,Incidence.fan,he,near,far]

def expectedRing {n : Nat} (i : Incidence n) (j : Fin n) (proxy : Bool) : List Nat :=
  (i.fan.ring (if proxy then .proxy j else .main j.succ)).map (contactKey i)

private theorem expectedRing_eq {n : Nat} (i : Incidence n) (j : Fin n) (proxy : Bool) :
    expectedRing i j proxy =
    [(if proxy then 8*j.val+1 else 8*(j.val+1))] ++
    (if !proxy && decide (j.val+1<n) then [8*(j.val+1)+2] else []) ++
    (edgeKey n (i.incoming j).first.val (n-1-j.val) (!proxy) ::
       (i.incoming j).extra.toList.map (fun z => edgeKey n z.val (n-1-j.val) proxy)) := by
  cases proxy with
  | true => simpa [expectedRing,Fan.ring,contactKey] using
      congrArg ((8*j.val+1) :: ·) (fan_keys i j true)
  | false =>
    have fan := fan_keys i j false
    by_cases h : j.val+1<n <;> simp [expectedRing,Fan.ring,in_succ,outFan,h,contactKey] at * <;> exact fan

theorem rootRing_bits {n : Nat} (t : AdjacencyTables (n+1)) (a : Var → Nat) :
    (ringPieces rootKeys).flatMap (Piece.bits a) =
      true :: encodeList unary ((t.incidence.cut.fan.ring (.main 0)).map (contactKey t.incidence.cut)) := by
  rw [ringPieces_bits]
  have h := main_source (n:=2*n) t.incidence.cut
  rw [h]; simp [rootKeys,simple,zero,Key.val,Lin.val]

def rowValue {n : Nat} (j : Fin (2*n+1)) (first extra : Nat) :=
  values (2*n+1) j.val (2*n-j.val) first extra

theorem bridgeRing {n : Nat} (t : AdjacencyTables (n+1)) (j : Fin (2*n+1))
    (h : j.val < n) (proxy : Bool) :
    (ringKeys proxy (decide (2*n-j.val=0)) true false).map (Key.val (rowValue j 0 0)) =
      expectedRing t.incidence.cut j proxy := by
  have inEq : t.incidence.cut.incoming j = Ports.single (bridgeTail ⟨j.val,h⟩) := by
    simp [Incidence.cut,headTag,h,Incidence.cutInAt]
  rw [expectedRing_eq,inEq]
  have hj : j.val+1 < 2*n+1 := by omega
  have hn : 2*n-j.val ≠ 0 := by omega
  cases proxy <;> simp [hj,hn,ringKeys,rowValue,values,Ports.single,bridgeTail,tailNum,
    mainMark,proxyMark,simple,finger,Key.val,Lin.val,register,plusOne,zero,edgeKey]

theorem oldRing {n : Nat} (t : AdjacencyTables (n+1)) (j : Fin (2*n+1))
    (h : ¬j.val<n) (proxy : Bool) :
    let v : Fin (n+1) := ⟨2*n-j.val,by omega⟩
    let p := t.incidence.incoming v
    (ringKeys proxy (decide (2*n-j.val=0)) false p.extra.isSome).map
      (Key.val (rowValue j p.first.val (extraVal p))) = expectedRing t.incidence.cut j proxy := by
  dsimp only
  let v : Fin (n+1) := ⟨2*n-j.val,by omega⟩
  let p := t.incidence.incoming v
  have inEq : t.incidence.cut.incoming j = p.map oldTail oldTail_inj := by
    simp [Incidence.cut,headTag,h,Incidence.cutInAt,p,v]
  rw [expectedRing_eq,inEq]
  change (ringKeys proxy _ false p.extra.isSome).map (Key.val (rowValue j p.first.val (extraVal p))) = _
  have hj : j.val < 2*n+1 := j.isLt
  by_cases hz : 2*n-j.val=0
  · have hlast : ¬j.val+1<2*n+1 := by omega
    cases proxy <;> cases he : p.extra <;>
      simp [ringKeys,rowValue,values,Ports.map,oldTail,tailNum,hz,hlast,he,extraVal,
        mainMark,proxyMark,simple,finger,Key.val,Lin.val,register,plusOne,zero,edgeKey]
  · have hlast : j.val+1<2*n+1 := by omega
    cases proxy <;> cases he : p.extra <;>
      simp [ringKeys,rowValue,values,Ports.map,oldTail,tailNum,hz,hlast,he,extraVal,
        mainMark,proxyMark,simple,finger,Key.val,Lin.val,register,plusOne,zero,edgeKey]

def diskWord {n : Nat} (i : Incidence n) (d : Disk (Pin i.options)) : Bits :=
  true :: (encodeKind d.kind ++ (d.pins.map (pinKey i)).flatMap encodeKey)

private theorem keyInterval {n : Nat} (i : Incidence n) (c : Contact i.options) :
    ((interval c).map (pinKey i)).flatMap encodeKey =
      false :: unary (contactKey i c) ++ (true :: unary (contactKey i c)) := by
  simp [interval,pinKey,encodeKey]

theorem markDisk_bits {n : Nat} (i : Incidence n) (d : Vertex n) (a : Var → Nat) (k : Template.Key)
    (hk : k.val a = contactKey i (.mark d)) :
    (diskPieces .mark [k]).flatMap (Piece.bits a) = diskWord i (markBox d) := by
  simp [diskPieces_bits,hk,diskWord,markBox,keyInterval,contactsToKeys,encodeKey]

private def tailCodes (n j head extra : Nat) (two : Bool) : List Nat :=
  (if two then [edgeKey n j extra false,edgeKey n j extra true] else []) ++
    [8*j+2,edgeKey n j head false,edgeKey n j head true]

private theorem tailDisk_eq {n : Nat} (i : Incidence n) (j : Fin n) :
    let p := i.outgoing j
    diskWord i (tailBox i.small j) =
      true :: (encodeKind (if p.extra.isSome then .binary else .fixed) ++
        (contactsToKeys (tailCodes n j.val (n-1-p.first.val) (n-1-extraVal p) p.extra.isSome)).flatMap encodeKey) := by
  dsimp only
  cases he : (i.outgoing j).extra with
  | none =>
    have har : i.options.arity j = 1 := by simp [Incidence.options,Ports.size,he]
    simp [diskWord,tailBox,har,keyInterval,contactsToKeys,tailCodes,extraVal,he,interval,pinKey,
      contactKey,first,Ports.nth,encodeKey,List.append_assoc]
  | some v =>
    have har : i.options.arity j = 2 := by simp [Incidence.options,Ports.size,he]
    simp [diskWord,tailBox,har,keyInterval,contactsToKeys,tailCodes,extraVal,he,interval,pinKey,
      contactKey,first,second,Ports.nth,Ports.last,encodeKey,List.append_assoc]

theorem bridgeBox {n : Nat} (t : AdjacencyTables (n+1)) (j : Fin (2*n+1)) (h : n < j.val) :
    (diskPieces .fixed (boxKeys true false)).flatMap (Piece.bits (rowValue j 0 0)) =
      diskWord t.incidence.cut (tailBox t.incidence.cut.small j) := by
  let k : Fin n := ⟨2*n-j.val,by omega⟩
  have outEq : t.incidence.cut.outgoing j = Ports.single (bridgeHead k) := by
    simp [Incidence.cut,tailTag,Nat.not_le.mpr h,Incidence.cutOutAt,k]
  have hj : j.val < 2*n+1 := j.isLt
  have hv : 2*n - (2*n-j.val) = j.val := by omega
  rw [diskPieces_bits,tailDisk_eq,outEq]
  simp [tailCodes,rowValue,values,Ports.single,bridgeHead,headNum,k,boxKeys,register,Lin.val,
    Key.val,simple,finger,zero,extraVal,edgeKey,hv]

theorem oldBox {n : Nat} (t : AdjacencyTables (n+1)) (j : Fin (2*n+1)) (h : j.val ≤ n) :
    let p := t.incidence.outgoing ⟨j.val,by omega⟩
    (diskPieces (if p.extra.isSome then .binary else .fixed) (boxKeys false p.extra.isSome)).flatMap
      (Piece.bits (rowValue j p.first.val (extraVal p))) = diskWord t.incidence.cut (tailBox t.incidence.cut.small j) := by
  dsimp only
  let p := t.incidence.outgoing ⟨j.val,by omega⟩
  have outEq : t.incidence.cut.outgoing j = p.map oldHead oldHead_inj := by
    simp [Incidence.cut,tailTag,h,Incidence.cutOutAt,p]
  rw [diskPieces_bits,tailDisk_eq,outEq]
  change true :: (encodeKind (if p.extra.isSome then _ else _) ++ _) = _
  have rev (v : Fin (n+1)) : 2*n-(2*n-v.val) = v.val := by have := v.isLt; omega
  cases he : p.extra <;> simp [tailCodes,rowValue,values,Ports.map,oldHead,headNum,boxKeys,register,Lin.val,
    Key.val,simple,finger,zero,extraVal,edgeKey,he,rev,p] at *

end DiceReduction.GraphBit.Template