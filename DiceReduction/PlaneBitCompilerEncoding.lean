import DiceReduction.BoardBitEncoding
import DiceReduction.GraphRingMachine

namespace DiceReduction.Plane.BitCompiler
open Encoding

abbrev Key := Bool × Nat
abbrev Scene := List (List Nat) × List (Disk Key)

def encodeList (enc : A → Bits) : List A → Bits
  | [] => [false]
  | a :: xs => true :: (enc a ++ encodeList enc xs)

def encodeKind : BoxKind → Bits
  | .mark => [false,false]
  | .fixed => [false,true]
  | .binary => [true,false]

def encodeKey (p : Key) : Bits := p.1 :: unary p.2

def encodeDisk (d : Disk Key) : Bits := encodeKind d.kind ++ d.pins.flatMap encodeKey

def encodeScene (rings : List (List Nat)) (ds : List (Disk Key)) : Bits :=
  encodeList (encodeList unary) rings ++ encodeList encodeDisk ds

abbrev Reader (A : Type) := Bits → Option (A × Bits)
def listAux (read : Reader A) : Nat → Reader (List A)
  | 0, _ => none
  | _+1, false :: tail => some ([],tail)
  | n+1, true :: bs => do
    let (a,rest) ← read bs
    let (xs,tail) ← listAux read n rest
    return (a::xs,tail)
  | _+1, [] => none

def readList (read : Reader A) (bs : Bits) := listAux read (bs.length+1) bs

def readMany (read : Reader A) : Nat → Reader (List A)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (a,rest) ← read bs
    let (xs,tail) ← readMany read n rest
    return (a::xs,tail)

def readKind : Reader BoxKind
  | false :: false :: rest => some (.mark,rest)
  | false :: true :: rest => some (.fixed,rest)
  | true :: false :: rest => some (.binary,rest)
  | _ => none

def readKey : Reader Key
  | b::xs => do
    let (c,rest) ← readUnary xs
    return ((b,c),rest)
  | [] => none

def readDisk : Reader (Disk Key) := fun x => do
  let (kind,rest) ← readKind x
  let (pins,tail) ← readMany readKey (arity kind) rest
  if h : pins.length = arity kind then return (⟨0,kind,pins,h⟩,tail) else none

def readScene (bs : Bits) : Option Scene := do
  let (rings,rest) ← readList (readList readUnary) bs
  let (ds,tail) ← readList readDisk rest
  if tail = [] then return (rings,ds) else none

theorem encLen (enc : A → Bits) (xs : List A) :
    xs.length + 1 ≤ (encodeList enc xs).length := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons a xs ih => simp only [encodeList,List.length_cons,List.length_append]; omega

theorem list_roundtrip (enc : A → Bits) (read : Reader B) (f : A → B)
    (valid : ∀ a tail, read (enc a ++ tail) = some (f a,tail))
    (xs : List A) (tail : Bits) :
    readList read (encodeList enc xs ++ tail) = some (xs.map f,tail) := by
  have aux (as : List A) (bs : Bits) (n : Nat) (hn : as.length+1 ≤ n) :
      listAux read n (encodeList enc as ++ bs) = some (as.map f,bs) := by
    induction as generalizing n with
    | nil => cases n with
      | zero => simp at hn
      | succ n => rfl
    | cons a as ih =>
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [encodeList,List.cons_append,List.append_assoc,listAux,valid,
          Option.bind_some,List.map_cons]
        simp [ih n (by simp only [List.length_cons] at hn; omega)]
  exact aux xs tail _ (by have := encLen enc xs; simp; omega)

private theorem many_roundtrip (enc : A → Bits) (read : Reader A)
    (valid : ∀ a tail, read (enc a ++ tail) = some (a,tail))
    (xs : List A) (tail : Bits) :
    readMany read xs.length (xs.flatMap enc ++ tail) = some (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp [List.flatMap_cons,List.append_assoc, readMany, valid, ih]

private theorem key_roundtrip (p : Key) (tail : Bits) :
    readKey (encodeKey p ++ tail) = some (p,tail) := by cases p; simp [readKey,encodeKey]

def noId (d : Disk A) : Disk A := {d with id := 0}

theorem disk_roundtrip (d : Disk Key) (tail : Bits) :
    readDisk (encodeDisk d ++ tail) = some (noId d,tail) := by
  have hk (k : BoxKind) (bs : Bits) : readKind (encodeKind k ++ bs) = some (k,bs) := by cases k <;> rfl
  have pins := many_roundtrip encodeKey readKey key_roundtrip d.pins tail
  rw [d.size] at pins
  simp [readDisk,encodeDisk,List.append_assoc,hk,pins,d.size,noId]

theorem scene_roundtrip (rings : List (List Nat)) (ds : List (Disk Key)) :
    readScene (encodeScene rings ds) = some (rings,ds.map noId) := by
  have row (as : List Nat) (bs : Bits) : readList readUnary (encodeList unary as ++ bs) = some (as,bs) := by
    simpa using list_roundtrip unary readUnary id readUnary_append as bs
  have rr := list_roundtrip (encodeList unary) (readList readUnary) id row rings (encodeList encodeDisk ds)
  have dd := list_roundtrip encodeDisk readDisk noId disk_roundtrip ds []
  simp only [List.map_id] at rr
  simp only [List.append_nil] at dd
  simp [readScene,encodeScene,rr,dd]

def numericMate (rows : List (List Nat)) (p : Key) : Key :=
  let pairs := rows.flatMap Graph.ringPairs
  let link := pairs.find? fun t => (if p.1 then t.2 else t.1) == p.2
  (!p.1, (link.map (fun t => if p.1 then t.1 else t.2)).getD p.2)

def sceneEvents (rows : List (List Nat)) (ds : List (Disk Key)) : Bits :=
  match compileDisks (numericMate rows) ds with
  | none => []
  | some cs => BoardBit.encodeEvents (cs.flatMap Macro.events)

def sweepBits (xs : Bits) : Bits := match readScene xs with
  | none => []
  | some (rows,ds) => sceneEvents rows ds

end DiceReduction.Plane.BitCompiler
