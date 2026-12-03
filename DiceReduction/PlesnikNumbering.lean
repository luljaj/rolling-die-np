import DiceReduction.PlesnikRouted

namespace DiceReduction.Plesnik
open SlotGraph

/-- Executable dense vertex names with inverse functions verified at both ends. -/
structure Numbering (V : Type) where
  size : Nat
  encode : V→Fin size
  decode : Fin size→V
  left : ∀ v,decode (encode v)=v
  right : ∀ i,encode (decode i)=i

namespace Numbering

def fin (n : Nat) : Numbering (Fin n) := ⟨n,id,id,fun _=>rfl,fun _=>rfl⟩

def sum (a : Numbering V) (b : Numbering W) : Numbering (Sum V W) where
  size := a.size+b.size
  encode := Sum.elim (fun v=>(a.encode v).castAdd b.size) (fun w=>Fin.natAdd a.size (b.encode w))
  decode := Fin.addCases (fun i=>Sum.inl (a.decode i)) (fun j=>Sum.inr (b.decode j))
  left := by rintro (v|w) <;> simp [a.left,b.left]
  right := Fin.addCases (fun i=>by simp [a.right]) (fun j=>by simp [b.right])

private def fourPairs : Numbering (Fin 4 × Bool) where
  size := 8
  encode z := ⟨2*z.1.val+(if z.2 then 1 else 0),by split <;> omega⟩
  decode i := (⟨i.val/2,by omega⟩,i.val%2==1)
  left := by
    rintro ⟨i,b⟩
    exact (by decide : ∀ (k : Fin 4) (s : Bool),
      ((⟨(2*k.val+(if s then 1 else 0))/2,by split <;> omega⟩ : Fin 4),
        (2*k.val+(if s then 1 else 0))%2==1)=(k,s)) i b
  right := by decide

def line (a : Numbering V) (b : Numbering W) : (k : Nat)→Numbering (Station.Line V W k)
  | 0 => b
  | k+1 => a.sum (line a b k)

theorem line_size (a : Numbering V) (b : Numbering W) (k : Nat) :
    (line a b k).size=k*a.size+b.size := by
  induction k with
  | zero => simp [line]
  | succ k ih => change a.size+(line a b k).size=(_+1)*_+_; rw [ih,Nat.succ_mul];omega

def baseNumbering (m r n : Nat) : Numbering (Base.Vertex m r n) :=
  let pair := (fin 2).sum (fin 2)
  line (fin 24) (line (fin 2) (line pair pair n) r) m

theorem base_size (m r n : Nat) : (baseNumbering m r n).size=24*m+2*r+4*n+4 := by
  simp only [baseNumbering,line_size,sum,fin];omega

def expandedNumbering (a : Numbering V) : (n : Nat)→Numbering (expanded n V)
  | 0 => a
  | n+1 => expandedNumbering (a.sum (fin 8)) n

theorem expanded_size (a : Numbering V) (n : Nat) : (expandedNumbering a n).size=a.size+8*n := by
  match n with
  | 0 => simp [expandedNumbering]
  | k+1 =>
    have ih := expanded_size (a.sum (fin 8)) k
    change (expandedNumbering (a.sum (fin 8)) k).size=_
    rw [ih];change a.size+8+8*k=_;omega

def installNumbering [DecidableEq V] (g : SlotGraph V) (a : Numbering V) :
    (op : Patch V)→Numbering (install g op).Vertex
  | .single _ => a.sum (fin 8)
  | .crossing _ _ => expandedNumbering ((a.sum (fin 8)).sum fourPairs) 5

def added : Patch V→Nat
  | .single _ => 8
  | .crossing _ _ => 56

theorem install_size [DecidableEq V] (g : SlotGraph V) (a : Numbering V) (op : Patch V) :
    (installNumbering g a op).size=a.size+added op := by
  cases op with
  | single _ => rfl
  | crossing _ _ => rw [installNumbering,expanded_size];rfl

def program [DecidableEq W] (g : SlotGraph W) (loc : V→W) (a : Numbering W) :
    (ops : List (Patch V))→Numbering (patchProgram g loc ops).Vertex
  | [] => a
  | op::ops =>
    let step := install g (op.map loc)
    letI := step.decEq
    program step.graph (step.original ∘ loc) (installNumbering g a (op.map loc)) ops

theorem program_size [DecidableEq W] (g : SlotGraph W) (loc : V→W) (a : Numbering W) (ops : List (Patch V)) :
    (program g loc a ops).size=a.size+(ops.map added).sum := by
  match ops with
  | [] => simp [program]
  | op::ops =>
    let step := install g (op.map loc)
    letI := step.decEq
    have ih := program_size step.graph (step.original ∘ loc) (installNumbering g a (op.map loc)) ops
    change (program step.graph _ _ ops).size=_
    rw [ih,install_size];cases op <;> simp [Patch.map,added,Nat.add_assoc]

def renumber (num : Numbering V) (g : SlotGraph V) : SlotGraph (Fin num.size) where
  root := num.encode g.root
  dest i b := num.encode (g.dest (num.decode i) b)
  enabled i b := g.enabled (num.decode i) b

private theorem mapTour {V W} {D : V→V→Prop} {E : W→W→Prop} (f : V→W) (g : W→V)
    (left : ∀ u,g (f u)=u) (right : ∀ v,f (g v)=v) (lift : ∀ u v,D u v→E (f u) (f v))
    {root : V} (h : Graph.HamiltonianCycle D root) : Graph.HamiltonianCycle E (f root) := by
  obtain ⟨xs,r,nd,all⟩ := h
  have steps {u : V} {ys : List V} (w : Graph.TourSteps D root u ys) :
      Graph.TourSteps E (f root) (f u) (ys.map f) := by
    induction w with
    | close e => exact .close (lift _ _ e)
    | hop e _ ih => exact .hop (lift _ _ e) ih
  exact ⟨xs.map f,steps r,nd.map f (fun u v ne eq=>ne (by simpa [left] using congrArg g eq)),
    fun v=>List.mem_map.mpr ⟨g v,all _,right v⟩⟩

theorem renumber_cycle (num : Numbering V) (g : SlotGraph V) :
    Graph.HamiltonianCycle (renumber num g).adj (renumber num g).root ↔ Graph.HamiltonianCycle g.adj g.root := by
  constructor
  · intro cert
    have e (u v) (ok : (renumber num g).adj u v) : g.adj (num.decode u) (num.decode v) := by
      obtain ⟨b,allowed,dest⟩ := ok
      exact ⟨b,allowed,by simpa [renumber,num.left] using congrArg num.decode dest⟩
    simpa [renumber,num.left] using mapTour num.decode num.encode num.right num.left e cert
  · exact mapTour num.encode num.decode num.left num.right (by
      rintro u v ⟨b,h,r⟩
      exact ⟨b,by simpa [renumber,num.left],by simp [renumber,num.left,r]⟩)

end Numbering
namespace Layout

def numbering (F : Formula n) : Numbering (routedGraph F).Vertex :=
  Numbering.program (Base.base F.length (relayNames F).length n) Base.vertex
    (Numbering.baseNumbering F.length (relayNames F).length n) (routedProgram F)

def numberedGraph (F : Formula n) := (numbering F).renumber (routedGraph F).graph

theorem numbered_hamiltonian (F : Formula n) :
    Graph.HamiltonianCycle (numberedGraph F).adj (numberedGraph F).root ↔ ∃ v,satisfies v F :=
  ((numbering F).renumber_cycle _).trans (routed_hamiltonian F)

theorem exact_size (F : Formula n) :
    (numbering F).size=24*F.length+2*(relayNames F).length+4*n+4+((routedProgram F).map Numbering.added).sum :=
  (Numbering.program_size _ _ _ _).trans (by rw [Numbering.base_size])

end Layout
end DiceReduction.Plesnik
