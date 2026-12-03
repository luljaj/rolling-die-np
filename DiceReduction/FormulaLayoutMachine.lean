import DiceReduction.FormulaLayoutMachinePack

namespace DiceReduction.FormulaLayoutBit.Machine
open Word Query Encoding Plesnik Plesnik.Layout Plesnik.PortGraphs

private theorem rowsHub_cubic (m : Nat) (hs : List HubRecord) (k : Nat) (h : HubRecord) :
    Cubic (layoutHubRows m hs k h) := by
  have good {portCount : Nat} {rings : List (List Nat)} (hg : ∀ row ∈ rings, row.length=3) :
      Cubic (rings.map fun row => (if h.top then row.reverse else row).map (fun d =>
        if d<portCount then layoutBoundaryEnd m hs k h d else hubEndCode k ((d-portCount)/2) ((d-portCount)%2==1))) := by
    intro row hr
    obtain ⟨r,hmem,rfl⟩ := List.mem_map.mp hr
    cases ht : h.top <;> simp [ht,hg r hmem]
  cases hop : h.op <;> simp only [layoutHubRows,hop]
  · apply good
    exact of_decide_eq_true rfl
  · apply good
    exact of_decide_eq_true rfl

theorem numericRows_cubic (m r n : Nat) (hs : List HubRecord) : Cubic (numericRows m r n hs) := by
  intro row hr
  simp only [numericRows,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range] at hr
  rcases hr with ((⟨i,hi,a,ha,rfl⟩|⟨j,hj,b,hb,rfl⟩)|⟨⟨h,k⟩,hk,hr⟩)
  · have good : ∀ i : Fin 24, ((splitClause.rings[i.val]?).getD []).length=3 := by decide
    simpa [layoutClauseRow] using good ⟨a,ha⟩
  · rfl
  · exact rowsHub_cubic m hs k h row hr

attribute [local irreducible] ribbonW numericW numericBits

def ribbonBits (x : Bits) := (ribbonW (.arg 0 : Word 1)).eval (fun _ => numericBits x)

def ribbonTransduction : Cook.Complexity.Transduction ribbonBits :=
  numericTransduction.seq (Word.transduction (ribbonW (.arg 0)))

theorem ribbonBits_encodeLayout (m r n : Nat) (hs : List HubRecord) :
    ribbonBits (encodeLayout m r n hs)=ribbonOfRows (numericRows m r n hs) :=
  eval_ribbonW (.arg 0 : Word 1) (fun _ => numericBits (encodeLayout m r n hs)) (numericRows m r n hs)
    (numericRows_cubic m r n hs) (numericBits_encode m r n hs)

end DiceReduction.FormulaLayoutBit.Machine