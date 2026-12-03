import DiceReduction.PlesnikPortMorphism
import DiceReduction.PlesnikNumbering

namespace DiceReduction.Plesnik.PortGraphs
open SlotGraph

def stubPair {k} (i : Fin (2*k+2)) : Fin (k+1) := ⟨i.val/2,by have := i.isLt; omega⟩

def terminals {k} (g : SlotGraph V) (sites : Fin (k+1)→Tag V)
    (unique : ∀ a b,sites a=sites b→a=b) : PortMap (Fin (2*k+2)) V where
  point i :=
    let s := sites (stubPair i)
    if i.val%2=0 then s.1 else g.dest s.1 s.2
  bit i _ := (sites (stubPair i)).2
  valid t := t.1.val%2=0 ∧ t.2=false
  trusted _ := False
  inject := by
    rintro ⟨i,b⟩ ⟨j,c⟩ ⟨hi,rfl⟩ ⟨hj,rfl⟩ eqv
    change i.val%2=0 at hi; change j.val%2=0 at hj
    simp only [if_pos hi,if_pos hj] at eqv
    have same := congrArg Fin.val (unique _ _ eqv)
    change i.val/2=j.val/2 at same
    have ij : i=j := Fin.ext (by omega)
    exact Prod.ext ij rfl

theorem terminals_agree {k} (g : SlotGraph V) (sites : Fin (k+1)→Tag V) (unique) :
    (terminals g sites unique).Agrees (stubs k) g := by
  refine ⟨?_,fun _ no => False.elim no⟩
  rintro ⟨i,b⟩ ⟨even,rfl⟩
  change i.val%2=0 at even
  have width := i.isLt
  have bounded : i.val+1<2*k+2 := by omega
  have other : (i.val+1)%2 ≠ 0 := by omega
  let j := (stubs k).dest i false
  have left : j.val=i.val+1 := Nat.mod_eq_of_lt bounded
  have pair : stubPair j=stubPair i := Fin.ext (by change j.val/2=i.val/2; rw [left]; omega)
  change g.dest (if i.val%2=0 then _ else _) _ = (if j.val%2=0 then _ else _)
  rw [if_pos even,pair,left,if_neg other]; rfl

def twoSlots (a : Coupling V) (i : Fin 2) : Tag V := if i.val=0 then a.1 else a.2
def fourSlots (a b : Coupling V) (i : Fin 4) : Tag V :=
  match i.val with | 0 => a.1 | 1 => b.2 | 2 => a.2 | _ => b.1

def slotCount : Patch V→Nat | .single _ => 1 | .crossing _ _ => 3
def patchSlots : (op : Patch V) → Fin (slotCount op + 1) → Tag V
  | .single a => twoSlots a
  | .crossing a b => fourSlots a b

def Separated (op : Patch V) := ∀ a b, patchSlots op a=patchSlots op b→a=b

abbrev TemplateBase (op : Patch V) := Fin (2*slotCount op+2)
def templateOp (op : Patch V) : Patch (TemplateBase op) :=
  match op with
  | .single _ => .single ((0,false),(2,false))
  | .crossing _ _ => .crossing ((0,false),(4,false)) ((6,false),(2,false))

def basedMap [DecidableEq V] (g : SlotGraph V) (op : Patch V) (distinct : Separated op) :
    PortMap (install (stubs (slotCount op)) (templateOp op)).Vertex (install g op).Vertex :=
  match op with
  | .single a => extendMap (terminals (k:=1) g (twoSlots a) distinct) (Fin 8)
  | .crossing a b => crossMap (terminals (k:=3) g (fourSlots a b) distinct)

theorem template_correct [DecidableEq V] (g : SlotGraph V) (op : Patch V) (distinct : Separated op) :
    (basedMap g op distinct).Agrees (install (stubs (slotCount op)) (templateOp op)).graph (install g op).graph := by
  cases op with
  | single a =>
    let t := terminals (k:=1) g (twoSlots a) distinct
    exact xor_agrees t (terminals_agree g _ _) (0,false) (2,false) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  | crossing a b =>
    let t := terminals (k:=3) g (fourSlots a b) distinct
    exact crossed_agrees t (terminals_agree g _ _) ((0,false),(4,false)) ((6,false),(2,false))
      ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem unchanged_xor [DecidableEq V] (g : SlotGraph V) (a b t : Tag V) (ha : t≠a) (hb : t≠b) :
    (g.xor a b).dest (.inl t.1) t.2 = .inl (g.dest t.1 t.2) := by
  simp only [SlotGraph.xor,SlotGraph.encode,if_neg ha,if_neg hb]

theorem unchanged_bundle [DecidableEq V] (g : SlotGraph V) (k) (cs : Fin k→Coupling V) (t : Tag V)
    (missing : ∀ i,t≠(cs i).1 ∧ t≠(cs i).2) :
    (wireAll g k cs).dest (oldVertex k t.1) t.2=oldVertex k (g.dest t.1 t.2) := by
  match k with
  | 0 => rfl
  | k+1 =>
    have lift {x y : Tag V} : x≠y → liftTag x≠liftTag y := by
      intro ne eqv
      exact ne (Prod.ext (Sum.inl.inj (congrArg Prod.fst eqv)) (congrArg (Prod.snd : Tag (V⊕Fin 8)→Bool) eqv))
    let rest := fun i : Fin k => liftPair (cs i.succ)
    have sub := unchanged_bundle (g.xor (cs 0).1 (cs 0).2) k rest (liftTag t)
      (fun i => ⟨lift (missing i.succ).1,lift (missing i.succ).2⟩)
    exact sub.trans (congrArg (oldVertex k) (unchanged_xor _ _ _ t (missing 0).1 (missing 0).2))

theorem unchanged_cross [DecidableEq V] (g : SlotGraph V) (v h : Coupling V) (t : Tag V)
    (v₀ : t≠v.1) (v₁ : t≠v.2) (h₀ : t≠h.1) (h₁ : t≠h.2) :
    (crossed g v h).dest (crossedOld t.1) t.2 = crossedOld (g.dest t.1 t.2) := by
  have lifted {a b : Tag V} : a≠b → outsideTag a≠outsideTag b := by
    intro ne eqv
    exact ne (Prod.ext (Sum.inl.inj (Sum.inl.inj (congrArg Prod.fst eqv)))
      (congrArg (Prod.snd : Tag (Core V)→Bool) eqv))
  have missing (i : Fin 5) : outsideTag t ≠ (mini h i).1 ∧ outsideTag t ≠ (mini h i).2 := by
    match i with
    | 0 => exact ⟨lifted h₀,(by intro eqv; cases eqv)⟩
    | 1 | 2 | 3 => exact ⟨(by intro eqv; cases eqv),(by intro eqv; cases eqv)⟩
    | 4 => exact ⟨(by intro eqv; cases eqv),lifted h₁⟩
  have sub := unchanged_bundle (crossCore g v) 5 (mini h) (outsideTag t) missing
  have dest := unchanged_xor g v.1 v.2 t v₀ v₁
  exact sub.trans (congrArg (fun x => oldVertex 5 (Sum.inl x : Core V)) dest)

theorem install_unchanged [DecidableEq V] (g : SlotGraph V) (op : Patch V) (t : Tag V)
    (away : ∀ i,t≠patchSlots op i) :
    (install g op).graph.dest ((install g op).original t.1) t.2 =
      (install g op).original (g.dest t.1 t.2) := by
  cases op with
  | single a => exact unchanged_xor g a.1 a.2 t (away 0) (away 1)
  | crossing v h => exact unchanged_cross g v h t (away 0) (away 2) (away 3) (away 1)

end DiceReduction.Plesnik.PortGraphs
