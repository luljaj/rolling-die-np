import DiceReduction.PlesnikSimple
import DiceReduction.GraphSourceMachine

namespace DiceReduction.Plesnik.Degree
open Layout

/-- Optionally reverse a fan of one or two distinct neighbors. The independent
    incoming and outgoing flags select their clockwise order in a rotation. -/
def orient : Graph.Ports A → Bool → Graph.Ports A
  | ⟨a,some b,ne⟩,true => ⟨b,some a,fun eq=>ne eq.symm⟩
  | p,_ => p

theorem orient_mem (p : Graph.Ports A) (swap : Bool) (x : A) :
    x∈(orient p swap).list ↔ x∈p.list := by
  obtain ⟨a,e,ne⟩ := p
  cases swap <;> cases e <;> simp [orient,Graph.Ports.list,or_comm]

def getFan (xs : List A) (size : xs.length=1 ∨ xs.length=2) (nd : xs.Nodup) : Graph.Ports A :=
  match xs with
  | [a] => .single a
  | [a,b] => ⟨a,some b,by simpa [ne_comm] using (List.nodup_cons.mp nd).1⟩
  | [] => False.elim (by simp at size)
  | _::_::_::_ => False.elim (by simp at size)

theorem getFan_list (xs : List A) (size nd) : (getFan xs size nd).list=xs := by
  match xs with
  | [a] | [a,_] => rfl
  | [] => simp at size
  | _::_::_::_ => simp at size

def ins (g : SlotGraph (Fin k)) (v : Fin k) :=
  ((arcs g).filter fun e=>decide (e.2=v)).map fun e=>e.1.1

def outs (g : SlotGraph (Fin k)) (v : Fin k) :=
  (slots g v).map (g.dest v)

theorem outs_mem (g : SlotGraph (Fin k)) (u v) : v∈outs g u ↔ g.adj u v := by
  simp [outs,slots,SlotGraph.adj,List.mem_filter,exists_and_left,and_assoc]

theorem ins_mem (g : SlotGraph (Fin k)) (u v) : u∈ins g v ↔ g.adj u v := by
  constructor
  · intro h
    obtain ⟨⟨⟨a,b⟩,d⟩,src,rfl⟩ := List.mem_map.mp h
    obtain ⟨ok,y⟩ := List.mem_filter.mp src
    obtain rfl := of_decide_eq_true y
    exact ⟨b,(mem_arcs ..).mp ok⟩
  · rintro ⟨b,ok,dest⟩
    exact List.mem_map.mpr ⟨((u,b),v),List.mem_filter.mpr ⟨(mem_arcs ..).mpr ⟨ok,dest⟩,by simp⟩,rfl⟩

private theorem arc_unique (g : SlotGraph (Fin k)) : (arcs g).Nodup := by
  have unique : (List.finRange k).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij;simp [List.finRange];omega
  have lift : ((tags g (List.finRange k)).map (fun t=>(t,head g t))).Nodup :=
    (tags_nodup g _ unique).map _ (fun _ _ ne eq=>ne (Prod.mk.inj eq).1)
  simpa [arcs,tags,head,slots,List.map_flatMap,List.map_map,Function.comp_def] using lift

private theorem slot_unique (g : SlotGraph (Fin k)) (sep : ∀ v,¬ParallelAt g v) (v : Fin k) (b c : Bool)
    (h : g.enabled v b=true) (i : g.enabled v c=true) (eq : g.dest v b=g.dest v c) : b=c := by
  cases b <;> cases c <;> first | rfl | exact (sep v ⟨i,eq⟩).elim | exact (sep v ⟨h,eq.symm⟩).elim

private theorem out_unique (g : SlotGraph (Fin k)) (sep : ∀ v,¬ParallelAt g v) (v : Fin k) : (outs g v).Nodup := by
  apply List.pairwise_map.mpr
  have clean : (slots g v).Nodup := (by decide : [false,true].Nodup).filter _
  apply clean.imp_of_mem
  intro a b ha hb ne eq
  exact ne (slot_unique g sep v a b (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2 eq)

private theorem in_unique (g : SlotGraph (Fin k)) (sep : ∀ v,¬ParallelAt g v) (v : Fin k) : (ins g v).Nodup := by
  apply List.pairwise_map.mpr
  apply ((arc_unique g).filter _).imp_of_mem
  rintro ⟨⟨u,b⟩,d⟩ ⟨⟨w,c⟩,e⟩ ha hb ne eq
  change u=w at eq
  subst w
  obtain ⟨a,ad⟩ := List.mem_filter.mp ha
  obtain ⟨z,ze⟩ := List.mem_filter.mp hb
  have dv : d=v := of_decide_eq_true ad
  have ev : e=v := of_decide_eq_true ze
  subst d;subst e
  obtain ⟨hb,eb⟩ := (mem_arcs ..).mp a
  obtain ⟨hc,ec⟩ := (mem_arcs ..).mp z
  obtain rfl := slot_unique g sep u b c hb hc (eb.trans ec.symm)
  exact ne rfl

theorem row_sizes (F : Formula n) (v : Fin (numbering F).size) :
    let g := numberedGraph F
    ((ins g v).length=1 ∧ (outs g v).length=2) ∨ ((ins g v).length=2 ∧ (outs g v).length=1) := by
  simpa only [ins,outs,List.length_map] using degree_pair F v

def incidence (F : Formula n) (swapOut swapIn : Fin (numbering F).size→Bool) : Graph.Incidence (numbering F).size where
  outgoing v := orient (getFan (outs (numberedGraph F) v) ((row_sizes F v).elim
    (fun h=>Or.inr h.2) (fun h=>Or.inl h.2)) (out_unique _ (numbered_separate F) v)) (swapOut v)
  incoming v := orient (getFan (ins (numberedGraph F) v) ((row_sizes F v).elim
    (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)) (in_unique _ (numbered_separate F) v)) (swapIn v)
  arcs u v := by rw [orient_mem,orient_mem,getFan_list,getFan_list,outs_mem,ins_mem]

theorem incidence_mem (F : Formula n) (so si : Fin (numbering F).size→Bool) (u v) :
    v∈((incidence F so si).outgoing u).list ↔ (numberedGraph F).adj u v := by
  simp only [incidence,orient_mem,getFan_list,outs_mem]

end DiceReduction.Plesnik.Degree
