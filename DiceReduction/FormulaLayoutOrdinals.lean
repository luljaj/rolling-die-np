import DiceReduction.FormulaLayoutRows

namespace DiceReduction.Plesnik
open SlotGraph PortGraphs

namespace Numbering

theorem install_original_val [DecidableEq V] (g : SlotGraph V) (a : Numbering V)
    (op : Patch V) (v : V) :
    ((installNumbering g a op).encode ((install g op).original v)).val=(a.encode v).val := by
  cases op <;> rfl

theorem program_original_val [DecidableEq W] (g : SlotGraph W) (loc : V→W) (a : Numbering W)
    (ops : List (Patch V)) (v : W) :
    ((program g loc a ops).encode ((patchProgram g loc ops).original v)).val=(a.encode v).val := by
  match ops with
  | [] => rfl
  | op::rest =>
    let step := install g (op.map loc)
    letI := step.decEq
    exact (program_original_val step.graph (step.original ∘ loc) (installNumbering g a (op.map loc))
      rest (step.original v)).trans (install_original_val g a _ v)

/-- Internal rows are consecutive after the host vertices, including all five
XOR expansions and the directed core of a crossing. -/
theorem install_internal_val [DecidableEq W] (g : SlotGraph W) (loc : V→W) (a : Numbering W)
    (op : Patch V) (sep : Separated (op.map loc)) (r : Fin (rowCount op)) :
    ((installNumbering g a (op.map loc)).encode ((mappedBasedMap g loc op sep).point (templateVertex op r))).val =
      a.size+r.val := by
  cases op <;> revert r <;> repeat' first | exact fun i => Fin.elim0 i | refine Fin.cases (by rfl) ?_

theorem program_internal_val [DecidableEq W] (g : SlotGraph W) (loc : V→W) (a : Numbering W)
    (ops : List (Patch V)) (sep : ∀ op ∈ ops, Separated (op.map loc))
    (k : Fin ops.length) (r : Fin (rowCount (ops.get k))) :
    ((program g loc a ops).encode ((stepPortMap g loc ops sep k).point (templateVertex _ r))).val =
      a.size+((ops.take k.val).map added).sum+r.val := by
  match ops with
  | [] => exact Fin.elim0 k
  | op::rest =>
    let st := install g (op.map loc)
    letI := st.decEq
    let a' := installNumbering g a (op.map loc)
    let sep' : ∀ p ∈ rest, Separated (p.map (st.original ∘ loc)) := fun p hp =>
      separated_map_comp loc st.original (fun e => st.injective e) p (sep p (List.mem_cons_of_mem _ hp))
    revert r
    refine Fin.cases ?_ (fun j r => ?_) k
    · intro r
      let v := (mappedBasedMap g loc op (sep op (List.mem_cons_self ..))).point (templateVertex op r)
      change ((program st.graph (st.original ∘ loc) a' rest).encode
        ((patchProgram st.graph (st.original ∘ loc) rest).original v)).val=_
      rw [program_original_val]
      exact install_internal_val g loc a op _ r
    · have ih := program_internal_val st.graph (st.original ∘ loc) a' rest sep' j r
      have plus : a'.size=a.size+added op := by
        rw [show a'.size=a.size+added (op.map loc) from install_size ..]
        cases op <;> rfl
      change ((program st.graph (st.original ∘ loc) a' rest).encode
        ((stepPortMap st.graph (st.original ∘ loc) rest sep' j).point (templateVertex _ r))).val=_
      rw [ih,plus]
      simp [Nat.add_assoc]

theorem line_cell_val (a : Numbering V) (b : Numbering W) (k : Nat) (i : Fin k) (v : V) :
    ((line a b k).encode (Station.atCell k i v)).val = i.val*a.size+(a.encode v).val := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Station.atCell,line,sum]
    · change a.size+((line a b k).encode (Station.atCell k j v)).val=_
      rw [ih,Fin.val_succ,Nat.succ_mul]
      omega

theorem line_tail_val (a : Numbering V) (b : Numbering W) (k : Nat) (w : W) :
    ((line a b k).encode (Station.atTail k w)).val = k*a.size+(b.encode w).val := by
  induction k with
  | zero => simp [line,Station.atTail]
  | succ k ih =>
    change a.size+((line a b k).encode (Station.atTail k w)).val=_
    rw [ih,Nat.succ_mul]
    omega

end Numbering

namespace Layout
attribute [local irreducible] routedProgram

theorem surfaceToFin_base_val (F : Formula n) (v : RailVertex F) :
    (surfaceToFin F (routedProgram_mapped_separated F) (.rail v)).val =
      ((Numbering.baseNumbering F.length (relayNames F).length n).encode v.emit).val :=
  Numbering.program_original_val _ _ _ _ _

theorem surfaceToFin_hub_val (F : Formula n) (h : HubIndex F) (r : Fin (hubRowCount F h)) :
    (surfaceToFin F (routedProgram_mapped_separated F) (.hub h r)).val =
      24*F.length+2*(relayNames F).length+4*n+4+
      (((routedProgram F).take (hubToOp F h).val).map Numbering.added).sum+r.val := by
  rw [← Numbering.base_size]
  exact Numbering.program_internal_val _ _ _ _ _ _ _


def railOrdinal (F : Formula n) : Rail F → Nat
  | .clause c => c.val
  | .relay j o => F.length+(relayId F j o).val
  | .variable x pos => F.length+(relayNames F).length+2*x.val+(!pos).toNat
  | .spare pos => F.length+(relayNames F).length+2*n+(!pos).toNat

def denseRailVertex (F : Formula n) (v : RailVertex F) :=
  ((Numbering.baseNumbering F.length (relayNames F).length n).encode v.emit).val

theorem denseRailVertex_clause (F : Formula n) (c : Fin F.length) (v : Fin 24) :
    denseRailVertex F (.clause c v)=24*c.val+v.val := by
  simp [denseRailVertex,RailVertex.emit,Numbering.baseNumbering,Numbering.line_cell_val,Numbering.fin,Nat.mul_comm]

theorem denseRailVertex_relay (F : Formula n) (j o) (v : Fin 2) :
    denseRailVertex F (.relay j o v)=24*F.length+2*(relayId F j o).val+v.val := by
  simp [denseRailVertex,RailVertex.emit,Numbering.baseNumbering,Numbering.line_cell_val,Numbering.line_tail_val,Numbering.fin,Nat.mul_comm,Nat.add_assoc]

theorem denseRailVertex_variable (F : Formula n) (x : Fin n) (b : Bool) (v : Fin 2) :
    denseRailVertex F (.variable x b v)=24*F.length+2*(relayNames F).length+4*x.val+2*(!b).toNat+v.val := by
  cases b <;> simp [denseRailVertex,RailVertex.emit,Numbering.baseNumbering,Numbering.line_cell_val,
    Numbering.line_tail_val,Numbering.fin,Numbering.sum,choosePair,Nat.mul_comm] <;> omega

theorem denseRailVertex_spare (F : Formula n) (b : Bool) (v : Fin 2) :
    denseRailVertex F (.spare b v)=24*F.length+2*(relayNames F).length+4*n+2*(!b).toNat+v.val := by
  cases b <;> simp [denseRailVertex,RailVertex.emit,Numbering.baseNumbering,Numbering.line_cell_val,
    Numbering.line_tail_val,Numbering.fin,Numbering.sum,choosePair,Nat.mul_comm] <;> omega

open FormulaLayoutBit

theorem denseSource_literal (F : Formula n) (c : Fin F.length) (i : Fin 3) :
    denseSource F (.literal c i)=24*c.val+8*i.val := by
  change denseRailVertex F (.clause c (ThreeOr.site i))=_
  rw [denseRailVertex_clause]
  exact congrArg _ ((by decide : ∀ i : Fin 3,(ThreeOr.site i).val=8*i.val) i)

theorem denseSource_relay (F : Formula n) (j : Fin (relayNames F).length) :
    denseSource F (.relay j)=24*F.length+2*j.val := by
  simp [denseSource,Base.vertex,Numbering.baseNumbering,Numbering.line_cell_val,
    Numbering.line_tail_val,Numbering.fin,Nat.mul_comm]

theorem denseSource_variable (F : Formula n) (x : Fin n) (b : Bool) :
    denseSource F (.variable x b)=24*F.length+2*(relayNames F).length+4*x.val+2*(!b).toNat := by
  simpa only [Nat.add_zero] using denseRailVertex_variable F x b 0

theorem denseSource_spare (F : Formula n) (b : Bool) :
    denseSource F (.spare b)=24*F.length+2*(relayNames F).length+4*n+2*(!b).toNat := by
  simpa only [Nat.add_zero] using denseRailVertex_spare F b 0

end Layout
end DiceReduction.Plesnik
