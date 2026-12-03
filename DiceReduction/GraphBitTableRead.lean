import DiceReduction.GraphBitEncoding
import DiceReduction.BitStreamMachine

namespace DiceReduction.GraphBit.TableRead
open Cook Cook.Bit Cook.Bit.DRoutine Graph Encoding
abbrev K := 20
abbrev ticks (n : Nat) := List.replicate n true
abbrev Row (n : Nat) := Ports (Fin n) × Ports (Fin n)

def rowBits (r : Row n) := encodePorts r.1 ++ encodePorts r.2

def rows (t : AdjacencyTables n) : List (Row n) :=
  (List.finRange n).map fun j => (t.incidence.outgoing j,t.incidence.incoming j)

theorem encodeTables_eq (t : AdjacencyTables n) :
    encodeTables t = unary n ++ (rows t).flatMap rowBits := by
  simp [encodeTables,rows,List.flatMap_map,rowBits]

private def skipStep : Option Bool → DRoutine K (Option Unit)
  | some true => pure none
  | _ => pure (some ())

private def skipUnary : DRoutine K Unit := loop (bind (pop 12) skipStep)

private theorem skip_unary (s : Nat) (bs : Bits) (m : Mem K) (hm : m 12 = unary s ++ bs) :
    skipUnary.Within m (2*s+2) () (mset m 12 bs) := by
  induction s generalizing m with
  | zero =>
    have run := Within.bind (f:=skipStep) (within_pop_cons (m:=m) 12 (b:=false) (bs:=bs) hm)
      (within_pure (some ()) _)
    exact Within.loop_done run
  | succ s ih =>
    let rem := unary s ++ bs
    have run := Within.bind (f:=skipStep) (within_pop_cons (m:=m) 12 (b:=true) (bs:=rem) hm)
      (within_pure none _)
    have tail := ih (mset m 12 rem) (mset_same ..)
    have tot := Within.loop_more run tail
    rw [mset_mset_same] at tot
    exact tot.mono (by omega)

private def storeStep (dst : Fin K) : Option Bool → DRoutine K (Option Unit)
  | some true => seq (push dst true) (pure none)
  | _ => pure (some ())

def storeUnary (dst : Fin K) := loop (bind (pop 12) (storeStep dst))

theorem store_unary (dst : Fin K) (ne : dst ≠ 12) (s : Nat) (bs : Bits) (m : Mem K)
    (hm : m 12 = unary s ++ bs) :
    (storeUnary dst).Within m (3*s+2) () (mset (mset m 12 bs) dst (ticks s ++ m dst)) := by
  induction s generalizing m with
  | zero =>
    have hp := Within.bind (f:=storeStep dst) (within_pop_cons (m:=m) 12 (b:=false) (bs:=bs) hm)
      (within_pure (some ()) _)
    have hz : mset (mset m 12 bs) dst (ticks 0 ++ m dst) = mset m 12 bs := by
      apply mset_self_eq; simp [ne,ticks]
    rw [hz]
    exact Within.loop_done hp
  | succ s ih =>
    let rem := unary s ++ bs
    let m1 := mset m 12 rem
    let m2 := mset m1 dst (true::m dst)
    have pushRun := within_push dst true m1
    rw [show m1 dst = m dst from mset_other _ ne _] at pushRun
    have hp := Within.bind (f:=storeStep dst) (within_pop_cons (m:=m) 12 (b:=true) (bs:=rem) hm)
      (pushRun.seq (within_pure none m2))
    have rec := ih m2 (by simp [m2,m1,ne.symm,rem])
    have eqv : mset (mset m2 12 bs) dst (ticks s ++ m2 dst) =
        mset (mset m 12 bs) dst (ticks (s+1) ++ m dst) := by
      simp only [m2,mset_same,mset_comm m1 ne,mset_mset_same,m1]
      congr 1
      rw [show ticks (s+1) = ticks s ++ [true] by simp [ticks,List.replicate_succ']]
      simp [List.append_assoc]
    rw [eqv] at rec
    exact (Within.loop_more hp rec).mono (by omega)

private def skipExtra : Option Bool → DRoutine K Unit
  | some true => skipUnary
  | _ => pure ()

private def skipPorts := seq skipUnary (bind (pop 12) skipExtra)
private def skipRow := seq skipPorts skipPorts

private theorem skip_ports (p : Ports (Fin n)) (bs : Bits) (m : Mem K) (h : m 12 = encodePorts p ++ bs) :
    skipPorts.Within m (3*(encodePorts p).length+3) () (mset m 12 bs) := by
  cases he : p.extra with
  | none =>
    have head := skip_unary p.first.val (false::bs) m (by simpa [encodePorts,he,List.append_assoc] using h)
    have flag := within_pop_cons (m:=mset m 12 (false::bs)) 12 (b:=false) (bs:=bs) (mset_same ..)
    rw [mset_mset_same] at flag
    have run := head.seq (Within.bind (f:=skipExtra) flag (within_pure () _))
    exact run.mono (by simp [encodePorts,he,unary]; omega)
  | some v =>
    let rem := unary v.val ++ bs
    have head := skip_unary p.first.val (true::rem) m (by simpa [encodePorts,he,List.append_assoc,rem] using h)
    have flag := within_pop_cons (m:=mset m 12 (true::rem)) 12 (b:=true) (bs:=rem) (mset_same ..)
    rw [mset_mset_same] at flag
    have tail := skip_unary v.val bs (mset m 12 rem) (mset_same ..)
    rw [mset_mset_same] at tail
    exact (head.seq (Within.bind (f:=skipExtra) flag tail)).mono (by simp [encodePorts,he,unary]; omega)

private theorem skip_row (r : Row n) (bs : Bits) (m : Mem K) (h : m 12 = rowBits r ++ bs) :
    skipRow.Within m (3*(rowBits r).length+6) () (mset m 12 bs) := by
  have h1 := skip_ports r.1 (encodePorts r.2 ++ bs) m (by simpa [rowBits,List.append_assoc] using h)
  have h2 := skip_ports r.2 bs (mset m 12 (encodePorts r.2 ++ bs)) (mset_same ..)
  rw [mset_mset_same] at h2
  exact (h1.seq h2).mono (by simp [rowBits]; omega)

private def skipRowsStep : Option Bool → DRoutine K (Option Unit)
  | some _ => seq skipRow (pure none)
  | none => pure (some ())

private def skipRows := loop (bind (pop 11) skipRowsStep)

private theorem skip_rows (rs : List (Row n)) (bs : Bits) (m : Mem K)
    (hi : m 11 = ticks rs.length) (hb : m 12 = rs.flatMap rowBits ++ bs) :
    skipRows.Within m (3*(rs.flatMap rowBits).length+8*rs.length+2) ()
      (mset (mset m 11 []) 12 bs) := by
  induction rs generalizing m with
  | nil =>
    have hp := within_pop_nil 11 hi
    have run := Within.loop_done (Within.bind (f:=skipRowsStep) hp (within_pure (some ()) _))
    change m 11 = [] at hi
    change m 12 = bs at hb
    simpa [mset_self_eq m 11 hi,mset_self_eq m 12 hb] using run
  | cons r rs ih =>
    let m1 := mset m 11 (ticks rs.length)
    let rem := rs.flatMap rowBits ++ bs
    let m2 := mset m1 12 rem
    have hp := within_pop_cons (m:=m) 11 (b:=true) (bs:=ticks rs.length) hi
    have row := skip_row r rem m1 (by simpa [m1,rem,List.append_assoc] using hb)
    have step := Within.bind (f:=skipRowsStep) hp (row.seq (within_pure none m2))
    have tail := ih m2 (by simp [m2,m1]) (mset_same ..)
    have hfin : mset (mset m2 11 []) 12 bs = mset (mset m 11 []) 12 bs := by
      unfold m2 m1
      rw [mset_comm _ (show (12:Fin K) ≠ 11 by decide),mset_mset_same,mset_mset_same]
    rw [hfin] at tail
    exact (Within.loop_more step tail).mono (by simp; omega)

def extraVal (p : Ports (Fin n)) : Nat := (p.extra.map Fin.val).getD 0

private def extraAction : Option Bool → DRoutine K Bool
  | some true => seq (storeUnary 9) (pure true)
  | _ => pure false

private def readFan : DRoutine K Bool := seq (storeUnary 8) (bind (pop 12) extraAction)

private theorem read_fan (p : Ports (Fin n)) (xs : Bits) (m : Mem K)
    (hm : m 12 = encodePorts p ++ xs) (h8 : m 8 = []) (h9 : m 9 = []) :
    readFan.Within m (4*(encodePorts p).length+6) p.extra.isSome
      (mset (mset (mset m 12 xs) 8 (ticks p.first.val)) 9 (ticks (extraVal p))) := by
  cases he : p.extra with
  | none =>
    let rem := false::xs
    have h1 := store_unary 8 (by decide) p.first.val rem m (by simpa [rem,encodePorts,he,List.append_assoc] using hm)
    rw [h8,List.append_nil] at h1
    let v := mset (mset m 12 rem) 8 (ticks p.first.val)
    have hp := within_pop_cons (m:=v) 12 (b:=false) (bs:=xs) (by simp [v,rem])
    simp only [v,mset_comm (mset m 12 rem) (show (8:Fin K) ≠ 12 by decide),mset_mset_same] at hp
    have hz := h1.seq (Within.bind (f:=extraAction) hp (within_pure false _))
    have self : mset (mset m 12 xs) 8 (ticks p.first.val) 9 = [] := by simp [h9]
    simp only [he,extraVal,Option.map_none,Option.getD_none,ticks,List.replicate_zero,Option.isSome_none,
      mset_self_eq _ 9 self]
    simpa [he,extraVal,h8,h9,mset_self_eq _ 9 self] using hz.mono (show _ ≤ 4*(encodePorts p).length+6 by simp [encodePorts,he,unary]; omega)
  | some z =>
    let rem := unary z.val ++ xs
    have h1 := store_unary 8 (by decide) p.first.val (true::rem) m (by simpa [rem,encodePorts,he,List.append_assoc] using hm)
    rw [h8,List.append_nil] at h1
    let v := mset (mset m 12 (true::rem)) 8 (ticks p.first.val)
    have hp := within_pop_cons (m:=v) 12 (b:=true) (bs:=rem) (by simp [v])
    simp only [v,mset_comm (mset m 12 (true::rem)) (show (8:Fin K) ≠ 12 by decide),mset_mset_same] at hp
    let u := mset (mset m 12 rem) 8 (ticks p.first.val)
    have h2 := store_unary 9 (by decide) z.val xs u (by simp [u,rem])
    simp only [u,mset_comm (mset m 12 rem) (show (8:Fin K) ≠ 12 by decide),mset_mset_same] at h2
    simp [h9] at h2
    have hz := h1.seq (Within.bind (f:=extraAction) hp (h2.seq (within_pure true _)))
    simpa [he,extraVal] using hz.mono (show _ ≤ 4*(encodePorts p).length+6 by simp [he,encodePorts,unary]; omega)

private def chooseFan (incoming : Bool) : DRoutine K Bool :=
  if incoming then seq skipPorts readFan else readFan

def choose (b : Bool) (r : Row n) := if b then r.2 else r.1

private theorem choose_fan (b : Bool) (r : Row n) (xs : Bits) (m : Mem K)
    (hm : m 12 = rowBits r ++ xs) (h8 : m 8 = []) (h9 : m 9 = []) :
    ∃ rest, rest.length ≤ (rowBits r).length+xs.length ∧
      (chooseFan b).Within m (5*(rowBits r).length+10) (choose b r).extra.isSome
        (mset (mset (mset m 12 rest) 8 (ticks (choose b r).first.val)) 9 (ticks (extraVal (choose b r)))) := by
  cases b with
  | false =>
    refine ⟨encodePorts r.2 ++ xs,by simp [rowBits],?_⟩
    apply (read_fan r.1 _ m (by simpa [rowBits,List.append_assoc] using hm) h8 h9).mono
    simp [rowBits]; omega
  | true =>
    refine ⟨xs,by omega,?_⟩
    have skip := skip_ports r.1 (encodePorts r.2 ++ xs) m (by simpa [rowBits,List.append_assoc] using hm)
    have read := read_fan r.2 xs (mset m 12 (encodePorts r.2 ++ xs)) (mset_same ..)
      (by simp [h8]) (by simp [h9])
    simp only [mset_mset_same] at read
    apply (skip.seq read).mono
    simp [rowBits]; omega

/-- Read a selected fan of the row indexed by the unary source register.
The original table is in register 10. On return, 8 holds the first
neighbor, 9 the optional second neighbor (zero if absent), and the
control bit reports whether the second neighbor is present. -/
def lookup (index : Fin K) (incoming : Bool) : DRoutine K Bool :=
  seq (copyAll 10 12 13) (seq (copyAll index 11 13)
    (seq skipRows (bind (chooseFan incoming) fun result => seq (clearStack 12) (pure result))))

theorem within_lookup (index : Fin K) (b : Bool) (pre : List (Row n)) (r : Row n) (post : List (Row n))
    (m : Mem K) (hi : m index = ticks pre.length)
    (ht : m 10 = (pre++r::post).flatMap rowBits)
    (idx : index ≠ 11 ∧ index ≠ 12 ∧ index ≠ 13)
    (h8 : m 8 = []) (h9 : m 9 = []) (h11 : m 11 = []) (h12 : m 12 = []) (h13 : m 13 = []) :
    (lookup index b).Within m (25*(m 10).length+20*pre.length+32) (choose b r).extra.isSome
      (mset (mset m 8 (ticks (choose b r).first.val)) 9 (ticks (extraVal (choose b r)))) := by
  let raw := (pre++r::post).flatMap rowBits
  let tail := post.flatMap rowBits
  let rem := rowBits r ++ tail
  have copy := within_copyAll (src:=(10:Fin K)) (dst:=12) (tmp:=13) (by decide) (by decide) (by decide) m h13
  rw [ht,h12,List.append_nil] at copy
  let m1 := mset m 12 raw
  have ci := within_copyAll (src:=index) (dst:=(11:Fin K)) (tmp:=13) idx.1 idx.2.2 (by decide) m1 (by simp [m1,h13])
  rw [show m1 index = ticks pre.length from by simp [m1,idx.2.1,hi],
      show m1 11=[] from by simp [m1,h11],List.append_nil,List.length_replicate] at ci
  let m2 := mset m1 11 (ticks pre.length)
  have skip := skip_rows pre rem m2 (mset_same ..) (by simp [m2,m1,raw,rem,tail])
  have reset : mset (mset m2 11 []) 12 rem = mset m 12 rem := by
    unfold m2
    rw [mset_mset_same]
    unfold m1
    rw [mset_comm m (show (12:Fin K) ≠ 11 by decide),mset_self_eq m 11 h11,mset_mset_same]
  rw [reset] at skip
  obtain ⟨rest,short,read⟩ := choose_fan b r tail (mset m 12 rem) (mset_same ..) (by simp [h8]) (by simp [h9])
  simp only [mset_mset_same] at read
  let p := choose b r
  let last := mset (mset (mset m 12 rest) 8 (ticks p.first.val)) 9 (ticks (extraVal p))
  have clr := within_clearStack 12 last
  rw [show last 12=rest from by simp [last]] at clr
  have finish : mset last 12 [] = mset (mset m 8 (ticks p.first.val)) 9 (ticks (extraVal p)) := by
    unfold last
    rw [mset_comm _ (show (9:Fin K) ≠ 12 by decide),mset_comm _ (show (8:Fin K) ≠ 12 by decide),
      mset_mset_same,mset_self_eq m 12 h12]
  rw [finish] at clr
  have run := copy.seq (ci.seq (skip.seq (Within.bind (f:=fun z => seq (clearStack 12) (pure z)) read (clr.seq (within_pure p.extra.isSome _)))))
  exact run.mono (by simp [ht,tail,List.length_append] at *; omega)

theorem lookup_table (t : AdjacencyTables n) (i : Fin n) (index : Fin K) (b : Bool) (m : Mem K)
    (hi : m index = ticks i.val) (ht : m 10 = (rows t).flatMap rowBits)
    (idx : index ≠ 11 ∧ index ≠ 12 ∧ index ≠ 13)
    (h8 : m 8 = []) (h9 : m 9 = []) (h11 : m 11 = []) (h12 : m 12 = []) (h13 : m 13 = []) :
    let p := if b then t.incidence.incoming i else t.incidence.outgoing i
    (lookup index b).Within m (25*(m 10).length+20*i.val+32) p.extra.isSome
      (mset (mset m 8 (ticks p.first.val)) 9 (ticks (extraVal p))) := by
  let rs := rows t
  let j := i.val
  have lt : j<rs.length := by simpa [j,rs,rows] using i.isLt
  have split : rs = rs.take j ++ rs[j] :: rs.drop (j+1) := by
    rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have len : (rs.take j).length = j := by simp [Nat.min_eq_left (Nat.le_of_lt lt)]
  have h := within_lookup index b (rs.take j) rs[j] (rs.drop (j+1)) m
    (by simpa only [len] using hi) (by rw [← split]; exact ht) idx h8 h9 h11 h12 h13
  rw [len] at h
  have read : rs[j] = (t.incidence.outgoing i,t.incidence.incoming i) := by
    simp only [rs,j,rows,List.getElem_map,List.getElem_finRange]; rfl
  simpa only [read,choose] using h

end DiceReduction.GraphBit.TableRead