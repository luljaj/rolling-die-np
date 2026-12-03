import DiceReduction.FormulaLayoutBit
import DiceReduction.BitStreamMachine

namespace DiceReduction.FormulaLayoutBit.Machine
open Cook Cook.Bit Cook.Tape.Stacks Encoding Plesnik Plesnik.SlotGraph

private inductive Mode
  | header (remaining : Fin 4)
  | marker | top | kind | stop
  | number (cross : Bool) (pos : Fin 4)
  | tagBit (cross : Bool) (pos : Fin 4)
deriving DecidableEq

private def taggedModes := ((List.finRange 4).flatMap fun i =>
  [Mode.number false i,.number true i,.tagBit false i,.tagBit true i])

private instance : Listed Mode where
  listing := ⟨(List.finRange 4).map Mode.header ++ [.marker,.top,.kind,.stop] ++ taggedModes,by
    intro f
    cases f with
    | header i => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩))
    | marker | top | kind | stop => simp
    | number b i | tagBit b i =>
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
      cases b <;> simp⟩

private def nextMode : Mode → Bool → Mode
  | .header i, true => .header i
  | .header i, false => if i=0 then .marker else .header ⟨i.val-1,by have := i.isLt; omega⟩
  | .marker,b => if b then .top else .stop
  | .top,_ => .kind
  | .kind,b => .number b 0
  | .number c p,b => if b then .number c p else .tagBit c p
  | .tagBit c p,_ => if p=3 || (!c && p=1) then .marker else .number c (p+1)
  | .stop,_ => .stop

/-- A fixed-width table of ten unary fields per hub. The four tag pairs
are in serialized coupling order. Missing tag pairs are zero padded. -/
def hubFields (h : HubRecord) : List Nat :=
  let pair := fun t : Tag Nat => [t.1,t.2.toNat]
  [h.top.toNat] ++ match h.op with
  | .single (a,b) => [0] ++ pair a ++ pair b ++ [0,0,0,0]
  | .crossing (a,b) (c,d) => [1] ++ pair a ++ pair b ++ pair c ++ pair d

theorem hubFields_length (h : HubRecord) : (hubFields h).length=10 := by
  rcases h with ⟨top,op⟩
  cases op <;> rfl

def fields (m r n : Nat) (hs : List HubRecord) := [hs.length,m,r,n] ++ hs.flatMap hubFields

private def normalize : BitStream Mode where
  next := nextMode
  emit
    | .header _,b | .number _ _,b => [b]
    | .top,b | .kind,b => unary b.toNat
    | .tagBit c p,b => unary b.toNat ++ (if !c && p=1 then [false,false,false,false] else [])
    | _,_ => []
  bound := 6
  bounded q b := by cases q <;> cases b <;> simp [unary] <;> split <;> decide

private def counter : BitStream Mode where
  next := nextMode
  emit
    | .marker,true => [true]
    | _,_ => []
  bound := 1
  bounded q b := by cases q <;> cases b <;> simp

private theorem unary_write (a : BitStream Q) (q q' : Q) (yes no xs : Bits)
    (ht : a.next q true=q) (hf : a.next q false=q') (et : a.emit q true=yes) (ef : a.emit q false=no)
    (n : Nat) : a.write q (unary n ++ xs) = (List.replicate n yes).flatten ++ no ++ a.write q' xs := by
  induction n with
  | zero => simp [unary,BitStream.write,hf,ef]
  | succ n ih =>
    change a.emit q true ++ a.write (a.next q true) (unary n ++ xs) = _
    rw [ht,et,ih]
    simp [List.replicate_succ,List.append_assoc]

private theorem copy_unary (q q' : Mode) (n : Nat) (xs : Bits)
    (ht : nextMode q true=q) (hf : nextMode q false=q')
    (et : normalize.emit q true=[true]) (ef : normalize.emit q false=[false]) :
    normalize.write q (unary n ++ xs) = unary n ++ normalize.write q' xs := by
  rw [unary_write normalize q q' [true] [false] xs ht hf et ef]
  simp [unary,List.flatten_replicate_singleton]

private theorem count_unary (q q' : Mode) (n : Nat) (xs : Bits)
    (ht : nextMode q true=q) (hf : nextMode q false=q')
    (et : counter.emit q true=[]) (ef : counter.emit q false=[]) :
    counter.write q (unary n ++ xs) = counter.write q' xs := by
  rw [unary_write counter q q' [] [] xs ht hf et ef]
  simp

private def afterTag (cross : Bool) (p : Fin 4) := nextMode (.tagBit cross p) false

private theorem norm_tag (cross : Bool) (p : Fin 4) (t : Tag Nat) (xs : Bits) :
    normalize.write (.number cross p) (encodeTag t ++ xs) =
      unary t.1 ++ unary t.2.toNat ++ (if !cross && p=1 then [false,false,false,false] else []) ++
        normalize.write (afterTag cross p) xs := by
  rw [encodeTag,List.append_assoc,copy_unary (.number cross p) (.tagBit cross p) _ _ rfl rfl rfl rfl]
  simp [BitStream.write,normalize,afterTag,nextMode,List.append_assoc]

private theorem cnt_tag (cross : Bool) (p : Fin 4) (t : Tag Nat) (xs : Bits) :
    counter.write (.number cross p) (encodeTag t ++ xs) = counter.write (afterTag cross p) xs := by
  rw [encodeTag,List.append_assoc,count_unary (.number cross p) (.tagBit cross p) _ _ rfl rfl rfl rfl]
  simp [BitStream.write,counter,afterTag,nextMode]

private theorem norm_hub (h : HubRecord) (xs : Bits) :
    normalize.write .marker ((true :: encodeHub h) ++ xs) = numbers (hubFields h) ++ normalize.write .marker xs := by
  rcases h with ⟨t,op⟩
  cases op with
  | single c =>
    rcases c with ⟨a,b⟩
    change unary t.toNat ++ (unary 0 ++ normalize.write (.number false 0) ((encodeTag a ++ encodeTag b) ++ xs)) = _
    rw [List.append_assoc,norm_tag,show afterTag false 0 = .number false 1 from rfl,norm_tag,
      show afterTag false 1 = .marker from rfl]
    simp [hubFields,numbers,unary,List.append_assoc]
  | crossing c d =>
    rcases c with ⟨a,b⟩; rcases d with ⟨c,d⟩
    change unary t.toNat ++ (unary 1 ++ normalize.write (.number true 0) (((encodeTag a ++ encodeTag b) ++
      (encodeTag c ++ encodeTag d)) ++ xs)) = _
    simp only [List.append_assoc]
    rw [norm_tag,show afterTag true 0 = .number true 1 from rfl,norm_tag,
      show afterTag true 1 = .number true 2 from rfl,norm_tag,show afterTag true 2 = .number true 3 from rfl,
      norm_tag,show afterTag true 3 = .marker from rfl]
    simp [hubFields,numbers,List.append_assoc]

private theorem cnt_hub (h : HubRecord) (xs : Bits) :
    counter.write .marker ((true :: encodeHub h) ++ xs) = true :: counter.write .marker xs := by
  rcases h with ⟨t,op⟩
  cases op with
  | single c =>
    rcases c with ⟨a,b⟩
    change true :: counter.write (.number false 0) ((encodeTag a ++ encodeTag b) ++ xs) = _
    rw [List.append_assoc,cnt_tag,show afterTag false 0 = .number false 1 from rfl,cnt_tag]
    rfl
  | crossing c d =>
    rcases c with ⟨a,b⟩; rcases d with ⟨c,d⟩
    change true :: counter.write (.number true 0) (((encodeTag a ++ encodeTag b) ++ (encodeTag c ++ encodeTag d)) ++ xs)=_
    simp only [List.append_assoc]
    rw [cnt_tag,show afterTag true 0 = .number true 1 from rfl,cnt_tag,
      show afterTag true 1 = .number true 2 from rfl,cnt_tag,show afterTag true 2 = .number true 3 from rfl,cnt_tag]
    rfl

private def counted := counter.output (.header 2) [] [false] true

private theorem count_layout (m r n : Nat) (hs : List HubRecord) :
    counted (encodeLayout m r n hs) = unary hs.length ++ encodeLayout m r n hs := by
  have fold (ls : List HubRecord) : counter.write .marker (ls.flatMap (fun h => true :: encodeHub h) ++ [false]) =
      List.replicate ls.length true := by
    induction ls with
    | nil => rfl
    | cons h ls ih => rw [List.flatMap_cons,List.append_assoc,cnt_hub,ih]; rfl
  have src : counter.write (.header 2) (encodeLayout m r n hs)=List.replicate hs.length true := by
    simp only [encodeLayout,List.append_assoc]
    rw [count_unary (.header 2) (.header 1) _ _ rfl rfl rfl rfl,
      count_unary (.header 1) (.header 0) _ _ rfl rfl rfl rfl,
      count_unary (.header 0) .marker _ _ rfl rfl rfl rfl,fold]
  simp [counted,BitStream.output,src,unary,List.append_assoc]

def fieldBits (x : Bits) := normalize.output (.header 3) [] [] false (counted x)

def fieldTransduction : Cook.Complexity.Transduction fieldBits :=
  (counter.transduction (.header 2) [] [false] true).seq (normalize.transduction (.header 3) [] [] false)

theorem fieldBits_encode (m r n : Nat) (hs : List HubRecord) :
    fieldBits (encodeLayout m r n hs) = numbers (fields m r n hs) := by
  have fold (ls : List HubRecord) :
      normalize.write .marker (ls.flatMap (fun h => true :: encodeHub h) ++ [false]) = numbers (ls.flatMap hubFields) := by
    induction ls with
    | nil => rfl
    | cons h ls ih =>
      rw [List.flatMap_cons,List.append_assoc,norm_hub,ih,List.flatMap_cons]
      simp [numbers,List.flatMap_append]
  simp only [fieldBits,count_layout,BitStream.output,Bool.false_eq_true,ite_false,List.nil_append,List.append_nil]
  simp only [encodeLayout,List.append_assoc]
  rw [copy_unary (.header 3) (.header 2) _ _ rfl rfl rfl rfl,
    copy_unary (.header 2) (.header 1) _ _ rfl rfl rfl rfl,copy_unary (.header 1) (.header 0) _ _ rfl rfl rfl rfl,
    copy_unary (.header 0) .marker _ _ rfl rfl rfl rfl,fold]
  simp [fields,numbers,List.flatMap_append,List.append_assoc]
end DiceReduction.FormulaLayoutBit.Machine