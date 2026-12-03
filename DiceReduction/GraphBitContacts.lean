import DiceReduction.GraphBitEncoding
import DiceReduction.PlaneBitCompilerEncoding

namespace DiceReduction.GraphBit
open Graph Plane Encoding

def edgeKey (n tail head : Nat) (side : Bool) : Nat :=
  8*(n*tail + head) + if side then 4 else 3

/-- Number each finger by the directed pair of endpoints and its side.
Both ends of a source edge can form the same key from their local fan. -/
def contactKey {n : Nat} (i : Incidence n) : Contact i.options → Nat
  | .mark (.main j) => 8*j.val
  | .mark (.proxy j) => 8*j.val+1
  | .root j => 8*j.val+2
  | .finger u c b => edgeKey n u.val (n-1-((i.outgoing u).nth c.val).val) b

private theorem edgeKey_inj {n : Nat} (u v u' v' : Fin n) (b b' : Bool)
    (eqv : edgeKey n u.val v.val b = edgeKey n u'.val v'.val b') :
    u = u' ∧ v = v' ∧ b = b' := by
  have key : n*u.val+v.val = n*u'.val+v'.val := by
    cases b <;> cases b' <;> simp [edgeKey] at eqv <;> omega
  have hn : 0<n := Nat.zero_lt_of_lt u.isLt
  have he := congrArg (fun z => z/n) key
  have hm := congrArg (fun z => z%n) key
  simp only [Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.div_eq_of_lt v'.isLt, Nat.add_zero] at he
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt v'.isLt] at hm
  refine ⟨Fin.ext he, Fin.ext hm, ?_⟩
  cases b <;> cases b' <;> simp_all [edgeKey] <;> omega

theorem contactKey_inj {n : Nat} (i : Incidence n) {c c' : Contact i.options}
    (eqv : contactKey i c = contactKey i c') : c = c' := by
  cases c with
  | mark d =>
    cases d <;> cases c' with
    | mark d' => cases d' <;> simp only [contactKey] at eqv <;> first | (congr 2; apply Fin.ext; omega) | omega
    | root _ => simp only [contactKey] at eqv; omega
    | finger _ _ b => cases b <;> simp [contactKey,edgeKey] at eqv <;> omega
  | root j =>
    cases c' with
    | mark d' => cases d' <;> simp only [contactKey] at eqv <;> omega
    | root j' => congr 1; apply Fin.ext; simp only [contactKey] at eqv; omega
    | finger _ _ b => cases b <;> simp [contactKey,edgeKey] at eqv <;> omega
  | finger u c b =>
    cases c' with
    | mark d' => cases d' <;> cases b <;> simp [contactKey,edgeKey] at eqv <;> omega
    | root _ => cases b <;> simp [contactKey,edgeKey] at eqv <;> omega
    | finger u' c' b' =>
      let rev (j : Fin n) : Fin n := ⟨n-1-j.val,by have := j.isLt; omega⟩
      obtain ⟨e,er,rfl⟩ := edgeKey_inj u (rev ((i.outgoing u).nth c.val)) u' (rev ((i.outgoing u').nth c'.val)) b b' eqv
      have et : (i.outgoing u).nth c.val = (i.outgoing u').nth c'.val := by
        apply Fin.ext
        have he := congrArg Fin.val er
        dsimp [rev] at he
        have h1 := ((i.outgoing u).nth c.val).isLt
        have h2 := ((i.outgoing u').nth c'.val).isLt
        omega
      subst u'
      have ec : c=c' := (i.outgoing u).nth_injective et
      subst c'
      rfl

def pinKey {n : Nat} (i : Incidence n) : Pin i.options → BitCompiler.Key
  | .odd c => (true,contactKey i c)
  | .even c => (false,contactKey i c)

def numericBoxes {n : Nat} (i : Incidence n) : List (Disk BitCompiler.Key) :=
  (boxes i.small).map fun d => ⟨0,d.kind,d.pins.map (pinKey i),by simp [d.size]⟩

def graphScene {n : Nat} (t : AdjacencyTables (n+1)) : Bits :=
  let i := t.incidence.cut
  BitCompiler.encodeScene ((rings i.fan.lists).map (List.map (contactKey i))) (numericBoxes i)

end DiceReduction.GraphBit