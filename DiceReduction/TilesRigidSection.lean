import DiceReduction.TilesRigidExterior
import DiceReduction.Regions

namespace DiceReduction.Tiles.RigidBoundary
open DiceSwitch Network
open Printer (render spanSum phase Phase)

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def rawLocal (ph : Phase) (m : Bool) (i : Fin 3) := (localPieces ph m)[i.val]?.getD []
def flipAt (m : Bool) (i : Fin 3) := m && i.val != 1
def canonicalLocal (ph : Phase) (m : Bool) (i : Fin 3) :=
  orient (rawLocal ph m i,flipAt m i)

def endCoord (m : Bool) (i : Fin 3) (last : Bool) : Square :=
  let capBase := if m then 1 else 0
  if i.val = 1 then (if last then 15 else 0,if m then 0 else 2)
  else (if i.val = 0 then 0 else 15,capBase + (if last then 1 else 0))

private def end? (p : List Visit) (last : Bool) := if last then p.getLast? else p.head?

private theorem localEnds : ∀ (ph : Phase) (m : Bool) (i : Fin 3) (last : Bool),
    (end? (canonicalLocal ph m i) last).any (fun v =>
      v.square == endCoord m i last &&
      pose v.orientation == Printer.bgPose (phase v.square.1) (phase (ph.val+v.square.2))) = true :=
  by decide

def portName (start left : Nat) (p : Square) : Port :=
  .seam (if p.1 = 0 then start else start+16) (left+p.2)

def coreWire (start left : Nat) (m : Bool) (i : Fin 3) : Wire :=
  ⟨portName start left (endCoord m i false),portName start left (endCoord m i true)⟩

def corePiece (w start a : Nat) (i : Fin 3) : PhysicalPiece :=
  let l := leftAt w a
  let m := mirrorAt w a
  ⟨coreWire start l m i, (canonicalLocal (phase l) m i).map (shift start l)⟩

noncomputable def inactivePiece (start z : Nat) : PhysicalPiece :=
  ⟨through start 16 z,straightPiece start z⟩

noncomputable def wired (w start a : Nat) : List PhysicalPiece :=
  (List.finRange 3).map (corePiece w start a) ++ (inactiveCols w a).map (inactivePiece start)

private theorem raw_mem : ∀ (ph : Phase) (m : Bool) (i : Fin 3), rawLocal ph m i ∈ localPieces ph m := by
  intro ph m i
  have n : (localPieces ph m).length = 3 := rfl
  have h : i.val < (localPieces ph m).length := by rw [n]; exact i.isLt
  simp [rawLocal,List.getElem?_eq_getElem h]

private theorem shift_orient (p : List Visit) (flip : Bool) (start l : Nat) :
    (orient (p,flip)).map (shift start l) = orient (p.map (shift start l),flip) := by
  cases flip <;> simp [orient]

private theorem core_valid' {w a : Nat} (six : 6≤w) (fits : a+2≤w)
    (pre tail : List Strip.Gate) (i : Fin 3) :
    ValidStrand (render w (by omega) (pre ++ .rigid a :: tail))
      (corePiece w (12+spanSum pre) a i).visits := by
  let l := leftAt w a
  let m := mirrorAt w a
  let raw := rawLocal (phase l) m i
  have mem : raw.map (shift (12+spanSum pre) l) ∈ corePieces w (12+spanSum pre) a :=
    List.mem_map.mpr ⟨raw,raw_mem _ _ _,rfl⟩
  change ValidStrand _ ((orient (raw,flipAt m i)).map (shift (12+spanSum pre) l))
  rw [shift_orient]
  exact (core_valid six fits pre tail _ mem).oriented (flipAt m i)

private theorem flatten_same (w start a : Nat) :
    ((wired w start a).map PhysicalPiece.visits).flatten.Perm
      (pieces w start a).flatten := by
  let run := fun i : Fin 3 => (rawLocal (phase (leftAt w a)) (mirrorAt w a) i).map (shift start (leftAt w a))
  have one (i : Fin 3) : ((corePiece w start a i).visits).Perm (run i) := by
    change ((orient (_, flipAt (mirrorAt w a) i)).map _).Perm _
    rw [shift_orient]
    cases flipAt (mirrorAt w a) i <;> first | exact List.Perm.refl _ | exact List.reverse_perm _
  have hcore := (one 0).append ((one 1).append ((one 2).append (List.Perm.refl [])))
  have align : ((((List.finRange 3).map (corePiece w start a)).map PhysicalPiece.visits).flatten).Perm
      (corePieces w start a).flatten := hcore
  simpa only [wired,pieces,List.map_append,List.flatten_append,List.map_map,
    inactivePiece,Function.comp_def] using align.append_right
      (((inactiveCols w a).map (straightPiece start)).flatten)

private def aux (w a : Nat) := leftAt w a + if mirrorAt w a then 0 else 2

private theorem col_shapes {w a : Nat} (six : 6≤w) (fits : a+2≤w) :
    (aux w a :: inactiveCols w a).Perm
      ((List.range w).filter fun x => x != a && x != a+1) := by
  let l := leftAt w a
  have fit : l+3 ≤ w := by dsimp [l,leftAt]; split <;> omega
  have all : ([l,l+1,l+2] ++ inactiveCols w a).Perm (List.range w) := by
    have triple : [l,l+1,l+2]=List.range' l 3 := by simp [List.range'_succ,Nat.add_assoc]
    rw [triple]
    apply (List.perm_append_comm_assoc _ _ _).trans
    rw [List.range_eq_range',List.range'_append_1]
    have cat := List.range'_append_1 (s:=0) (m:=l) (n:=3+(w-(l+3)))
    simp only [Nat.zero_add] at cat
    rw [cat,show l+(3+(w-(l+3)))=w by omega,List.range_eq_range']
  have part := all.filter (fun z => z != a && z != a+1)
  have keep : (inactiveCols w a).filter (fun z => z != a && z != a+1) = inactiveCols w a := by
    apply List.filter_eq_self.mpr
    intro z hz
    have h : z<l ∨ l+3≤z := by
      rcases List.mem_append.mp hz with early | late
      · exact Or.inl (List.mem_range.mp early)
      · exact Or.inr (List.mem_range'_1.mp late).1
    dsimp [l,leftAt] at h
    split at h <;> simp only [Bool.and_eq_true,bne_iff_ne] <;> omega
  rw [List.filter_append,keep] at part
  by_cases norm : a+2<w
  · simpa [l,leftAt,mirrorAt,aux,norm,show ¬w≤a+2 by omega] using part
  · have L : leftAt w a = a-1 := if_neg norm
    have M : mirrorAt w a = true := by simp [mirrorAt]; omega
    have ne0 : a-1≠a := by omega
    have ne1 : a-1≠a+1 := by omega
    simpa [l,L,aux,M,ne0,ne1,show a-1+1=a by omega,show a-1+2=a+1 by omega] using part

private theorem wire_shapes {w a : Nat} (six : 6≤w) (fits : a+2≤w) (start : Nat) :
    ((wired w start a).map PhysicalPiece.wire).Perm (rigidWires w start a) := by
  let cap : Wire := ⟨.seam start a,.seam start (a+1)⟩
  let cup : Wire := ⟨.seam (start+16) a,.seam (start+16) (a+1)⟩
  have capBase : leftAt w a + (if mirrorAt w a then 1 else 0) = a := by
    unfold leftAt mirrorAt; split <;> rename_i cond
    · simp [show ¬ w≤a+2 by omega]
    · simp [show w≤a+2 by omega]; omega
  have atom : ((List.finRange 3).map (fun i => (corePiece w start a i).wire)) =
      [cap,through start 16 (aux w a),cup] := by
    change [coreWire start (leftAt w a) (mirrorAt w a) 0,coreWire start (leftAt w a) (mirrorAt w a) 1,
      coreWire start (leftAt w a) (mirrorAt w a) 2] = _
    simp [coreWire,portName,endCoord,through,cap,cup,aux,←Nat.add_assoc,capBase]
  simp only [wired,List.map_append,List.map_map,Function.comp_def,atom,inactivePiece,rigidWires]
  exact List.Perm.cons cap (((List.Perm.swap cup (through start 16 (aux w a)) _)).trans
    (List.Perm.cons cup ((col_shapes six fits).map (through start 16))))

private theorem start_phase (pre : List Strip.Gate) : (12+spanSum pre)%4=0 := by
  induction pre with
  | nil => decide
  | cons g tail ih => cases g <;> simp only [Printer.spanSum_cons,Printer.span] <;> omega

private theorem end_map (s : List Visit) (start l : Nat) (last : Bool) :
    end? (s.map (shift start l)) last = (end? s last).map (shift start l) := by
  cases last <;> simp [end?]

private theorem core_touch (w start a : Nat) (i : Fin 3) (last : Bool) (multiple : start%4=0)
    (v : Visit) (edge : end? (corePiece w start a i).visits last = some v) :
    Touches (portName start (leftAt w a) (endCoord (mirrorAt w a) i last)) v := by
  let l := leftAt w a
  let m := mirrorAt w a
  let s := canonicalLocal (phase l) m i
  change end? (s.map (shift start l)) last = some v at edge
  rw [end_map] at edge
  cases h : end? s last with
  | none => simp [h] at edge
  | some u =>
    have uv : shift start l u = v := by simpa [h] using edge
    subst v
    have e := localEnds (phase l) m i last
    change (end? s last).any _ = true at e
    simp only [h,Option.any_some,Bool.and_eq_true,beq_iff_eq] at e
    change Touches (portName start l (endCoord m i last)) (shift start l u)
    rw [←e.1]
    have pY : phase (start+u.square.1)=phase u.square.1 := Fin.ext (by dsimp [phase]; omega)
    have pX : phase (l+u.square.2)=phase ((phase l).val+u.square.2) :=
      Fin.ext (by dsimp [phase]; omega)
    have onEnd : u.square.1=0 ∨ u.square.1=15 := by
      rw [e.1]
      have t : ∀ (m : Bool) (i : Fin 3) (b : Bool),
        (endCoord m i b).1=0 ∨ (endCoord m i b).1=15 := by decide
      exact t m i last
    unfold portName
    rcases onEnd with first | bottom
    · rw [if_pos first]
      exact ⟨rfl,Or.inl (by change start+u.square.1=start; omega),by
        change pose u.orientation=Printer.bgPose (phase (start+u.square.1)) (phase (l+u.square.2))
        rw [pY,pX]; exact e.2⟩
    · rw [if_neg (show ¬u.square.1=0 by omega)]
      exact ⟨rfl,Or.inr (by change start+u.square.1+1=start+16; omega),by
        change pose u.orientation=Printer.bgPose (phase (start+u.square.1)) (phase (l+u.square.2))
        rw [pY,pX]; exact e.2⟩

private theorem core_aligned (w start a : Nat) (i : Fin 3) (multiple : start%4=0) :
    Aligned (corePiece w start a i) :=
  ⟨core_touch w start a i false multiple, core_touch w start a i true multiple⟩

private theorem inactive_aligned (start z : Nat) (multiple : start%4=0) : Aligned (inactivePiece start z) := by
  have eq : straightPiece start z = (List.finRange 16).map (fun k : Fin 16 =>
      Printer.straightVisit start z ⟨k.val,by omega⟩) := by
    unfold straightPiece Printer.straightPath
    rw [←List.map_take]
    rfl
  have first : (straightPiece start z).head? = some (Printer.straightVisit start z 0) := by
    rw [eq,List.head?_map]; rfl
  have last : (straightPiece start z).getLast? = some (Printer.straightVisit start z 15) := by
    rw [eq,List.getLast?_map]; rfl
  constructor
  · intro v h
    change (straightPiece start z).head? = some v at h
    rw [first,Option.some.injEq] at h
    subst v
    refine ⟨rfl,Or.inl (by simp [Printer.straightVisit]),?_⟩
    change pose (Printer.bgRotation 0 z) = Printer.bgPose (phase (start+0)) (phase z)
    rw [Printer.bgRotation_eq,show phase (start+0)=phase 0 from Fin.ext (by dsimp [phase]; omega)]
  · intro v h
    change (straightPiece start z).getLast? = some v at h
    rw [last,Option.some.injEq] at h
    subst v
    refine ⟨rfl,Or.inr (by change start+15+1=start+16; omega),?_⟩
    change pose (Printer.bgRotation 15 z) = Printer.bgPose (phase (start+15)) (phase z)
    rw [Printer.bgRotation_eq,show phase (start+15)=phase 15 from Fin.ext (by dsimp [phase]; omega)]

theorem wired_valid {w a : Nat} (six : 6≤w) (fits : a+2≤w)
    (pre tail : List Strip.Gate) (p : PhysicalPiece) (hp : p∈wired w (12+spanSum pre) a) :
    ValidStrand (render w (by omega) (pre ++ .rigid a :: tail)) p.visits := by
  rcases List.mem_append.mp hp with active | rest
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp active
    exact core_valid' six fits pre tail i
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp rest
    exact pieces_valid six fits pre tail _ (List.mem_append_right _
      (List.mem_map.mpr ⟨z,hz,rfl⟩))

/-- A whole rigid gate as the same concrete Section used by the frame,
    switch and bottom cap. The wire multiset is exactly rigidWires. -/
noncomputable def rigidSection {w a : Nat} (six : 6≤w) (fits : a+2≤w) (pre tail : List Strip.Gate) :
    Section (render w (by omega) (pre ++ .rigid a :: tail))
      (rigidWires w (12+spanSum pre) a) (rectRows (12+spanSum pre) 16 w) where
  pieces := wired w (12+spanSum pre) a
  shapes := wire_shapes six fits _
  valid := wired_valid six fits pre tail
  partition := by
    let start := 12+spanSum pre
    have h := ((flatten_same w start a).map Visit.square).trans (pieces_partition six fits start)
    have eq : region w start = rectCols start 16 w := by
      unfold region rectCols
      rw [←finiteRows start 16]; simp only [List.map_map,Function.comp_def]
    rw [eq] at h
    exact h.trans (rectCols_perm_rows start 16 w)
  aligned := by
    intro p hp
    rcases List.mem_append.mp hp with active | rest
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp active
      exact core_aligned _ _ _ i (start_phase pre)
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp rest
      exact inactive_aligned _ z (start_phase pre)

end DiceReduction.Tiles.RigidBoundary
