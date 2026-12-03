import DiceReduction.PlaneBitCompilerMate

namespace DiceReduction.Plane.BitCompiler
open Cook Cook.Bit Cook.Bit.DRoutine Cook.Tape.Stacks Encoding Words

structure ProbeRegs (k : Nat) where
  src : Fin k
  query : Fin k
  tmp : Fin k
  sq : src ≠ query
  st : src ≠ tmp
  tq : tmp ≠ query

namespace ProbeRegs

def test (r : ProbeRegs k) (side : Bool) : Op k Bool :=
  (Op.getBit r.src).bind fun b =>
  (Op.unaryTo r.src r.tmp r.st).seq ((Op.equalLen r.tmp r.query r.tq).bind fun same =>
    (Op.clear r.tmp).seq (Op.pure (same && (b == some side))))

private theorem test_spec (r : ProbeRegs k) (q p : Key) (rest : Bits) (m : Mem k)
    (source : m r.src = encodeKey p ++ rest) (key : m r.query = (unary q.2).reverse) (tmp : m r.tmp = []) :
    (r.test q.1).pre m ∧ (r.test q.1).eval m = (decide (p = q),mset m r.src rest) ∧
    (r.test q.1).cost m ≤ 20*(p.2+1)+20 := by
  obtain ⟨ps,a⟩ := p
  obtain ⟨qs,b⟩ := q
  change m r.src = ps :: (unary a ++ rest) at source
  let u := mset m r.src (unary a ++ rest)
  have unary := Op.unary_run r.src r.tmp r.st a rest u (by simp [u])
  have shape : advance u r.src r.tmp rest (Encoding.unary a) =
      mset (mset m r.src rest) r.tmp (Encoding.unary a).reverse := by
    simp [advance,u,r.st.symm,tmp]
  rw [shape] at unary
  have reset : mset (mset m r.src rest) r.tmp [] = mset m r.src rest :=
    mset_self_eq _ _ (by simp [r.st.symm,tmp])
  simp only [test,Op.bind,Op.seq,Op.getBit,source,List.head?_cons,List.tail_cons,Op.clear,
    Op.equalLen,Op.pure,unary.1,unary.2.1,unary.2.2, u, mset_mset_same,reset,mset_same,
    mset_other _ r.tq.symm,mset_other _ r.sq.symm,key, Prod.mk.injEq,List.length_reverse,
    BoardBit.unary_length] at *
  cases ps <;> cases qs <;> simp_all [u] <;> omega

def pins (r : ProbeRegs k) (side : Bool) : (n : Nat) → Op k (Option (Fin n))
  | 0 => Op.pure none
  | n+1 => (r.test side).bind fun hit =>
    (pins r side n).bind fun rest => Op.pure (if hit then some 0 else rest.map Fin.succ)

def first (q : Key) : (xs : List Key) → Option (Fin xs.length)
  | [] => none
  | p::xs => if p=q then some ⟨0,by simp⟩ else (first q xs).map Fin.succ

theorem first_lookup (q : Key) (xs : List Key) :
    (first q xs).map Fin.val = (lookupPin q xs).map (fun h => h.pre.length) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases hp : p=q
    · subst p; simp [first,lookupPin,search]
    · simp only [first,hp,if_false,lookupPin,search] at ih ⊢
      cases hf : first q xs <;> cases hl : search (fun a => if a=q then some () else none) xs <;>
        simp [hf,hl] at ih ⊢ <;> omega

theorem pins_spec (r : ProbeRegs k) (q : Key) (xs : List Key) (rest : Bits) (m : Mem k)
    (source : m r.src = xs.flatMap encodeKey ++ rest) (key : m r.query = (unary q.2).reverse) (tmp : m r.tmp = []) :
    (r.pins q.1 xs.length).pre m ∧
    (r.pins q.1 xs.length).eval m = (first q xs,mset m r.src rest) ∧
    (r.pins q.1 xs.length).cost m ≤ 42*((xs.flatMap encodeKey).length+1) := by
  induction xs generalizing m with
  | nil => simp [pins,Op.pure,first,mset_self_eq m r.src (by simpa using source)]
  | cons p xs ih =>
    let more := xs.flatMap encodeKey ++ rest
    have one := r.test_spec q p more m (by simpa [more,List.flatMap_cons,List.append_assoc] using source) key tmp
    have tail := ih (mset m r.src more) (by simp [more]) (by simp [r.sq.symm,key]) (by simp [r.st.symm,tmp])
    simp only [List.length_cons,pins,Op.bind,one.1,one.2.1,tail.1,tail.2.1,Op.pure,
      mset_mset_same,first,decide_eq_true_eq,true_and,and_true,Prod.mk.injEq, and_self, true_and]
    constructor
    · rfl
    · have bound := Nat.add_le_add one.2.2 tail.2.2
      simp only [List.flatMap_cons,List.length_append,encodeKey,List.length_cons,BoardBit.unary_length]
      omega

def kind (r : ProbeRegs k) : Op k BoxKind :=
  (Op.getBit r.src).bind fun b => (Op.getBit r.src).bind fun c =>
    Op.pure (if b == some true then .binary else if c == some true then .fixed else .mark)

theorem kind_spec (r : ProbeRegs k) (t : BoxKind) (xs : Bits) (m : Mem k)
    (hm : m r.src = encodeKind t ++ xs) :
    r.kind.pre m ∧ r.kind.eval m = (t,mset m r.src xs) ∧ r.kind.cost m = 3 := by
  cases t <;> simp [kind,Op.bind,Op.getBit,Op.pure,hm,encodeKind]

instance : Listed BoxKind := ⟨⟨[.mark,.fixed,.binary], fun t => by cases t <;> simp⟩⟩

private def wide (t : BoxKind) (i : Fin (arity t)) : Fin 10 :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by cases t <;> decide)⟩

private def tagged (r : ProbeRegs k) (side : Bool) (t : BoxKind) : Op k (Option (BoxKind × Fin 10)) :=
  (r.pins side (arity t)).bind fun opt => Op.pure (opt.map (fun i => (t,wide t i)))

def diskProbe (r : ProbeRegs k) (side : Bool) : Op k (Option (BoxKind × Fin 10)) :=
  r.kind.bind (r.tagged side)

def diskHit (q : Key) (d : Disk Key) : Option (BoxKind × Fin 10) :=
  (first q d.pins).map fun i => (d.kind,wide d.kind (i.cast d.size))

private theorem pins_size (r : ProbeRegs k) (q : Key) (xs : List Key) (n : Nat) (h : xs.length = n)
    (rest : Bits) (m : Mem k) (s : m r.src = xs.flatMap encodeKey ++ rest)
    (key : m r.query = (unary q.2).reverse) (tmp : m r.tmp = []) :
    (r.pins q.1 n).pre m ∧ (r.pins q.1 n).eval m =
    ((first q xs).map (fun i => i.cast h),mset m r.src rest) ∧
    (r.pins q.1 n).cost m ≤ 42*((xs.flatMap encodeKey).length+1) := by
  subst n
  simpa using r.pins_spec q xs rest m s key tmp

theorem disk_spec (r : ProbeRegs k) (q : Key) (d : Disk Key) (rest : Bits) (m : Mem k)
    (src : m r.src = encodeDisk d ++ rest) (key : m r.query = (unary q.2).reverse) (tmp : m r.tmp = []) :
    (r.diskProbe q.1).pre m ∧ (r.diskProbe q.1).eval m = (diskHit q d,mset m r.src rest) ∧
    (r.diskProbe q.1).cost m ≤ 50*((encodeDisk d).length+1) := by
  let tail := d.pins.flatMap encodeKey ++ rest
  have tag := r.kind_spec d.kind tail m (by simpa [encodeDisk,tail,List.append_assoc] using src)
  have rec := r.pins_size q d.pins _ d.size rest (mset m r.src tail) (by simp [tail])
    (by simp [r.sq.symm,key]) (by simp [r.st.symm,tmp])
  simp only [diskProbe,Op.bind,tag.1,tag.2.1,tag.2.2,true_and]
  simp only [tagged,Op.bind,rec.1,rec.2.1,
    Op.pure,mset_mset_same,true_and,and_true,Prod.mk.injEq]
  constructor
  · unfold diskHit
    cases first q d.pins <;> rfl
  · have bound := rec.2.2
    simp only [encodeDisk,List.length_append]
    omega

end ProbeRegs
end DiceReduction.Plane.BitCompiler
