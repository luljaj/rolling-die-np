import DiceReduction.PlesnikFanOrder
import DiceReduction.PlesnikStationDisk

namespace DiceReduction.Plesnik.Layout
open Graph.Rotation

/-- Splitting a doubled directed slot at its attachment sites gives a
chain from the common station entry to its exit. The clockwise polygon
follows the upper chain forwards and the lower chain backwards. -/
def chainEdges (a : V) : List V → V → List (V×V)
  | [],b=>[(a,b)]
  | x::xs,b=>(a,x)::chainEdges x xs b

def boundaryPairs (entry exit : V) (upper lower : List V) :=
  chainEdges entry upper exit ++ chainEdges exit lower.reverse entry

private theorem chain_cat (s t u : V) (pre post : List V) :
    chainEdges s (pre++t::post) u=chainEdges s pre t ++ chainEdges t post u := by
  induction pre generalizing s with
  | nil => rfl
  | cons k pre ih => simp [chainEdges,ih]

theorem reverse_chain (a b : V) (xs : List V) :
    chainEdges b xs.reverse a=(chainEdges a xs b).reverse.map Prod.swap := by
  induction xs generalizing a with
  | nil => rfl
  | cons k rest ih => simp [List.reverse_cons,chain_cat,chainEdges,ih]

private theorem chain_zip (a b : V) (xs : List V) :
    chainEdges a xs b=(a::xs).zip (xs++[b]) := by
  induction xs generalizing a with
  | nil => rfl
  | cons k xs ih => exact congrArg ((a,k)::·) (ih k)

/-- The two neighbouring sockets of each actual numbered station-disk
edge are precisely successive rail attachments, including the closing
edge. This enumeration applies at any multiplicity on either rail. -/
theorem polygon_edges (entry exit : V) (upper lower : List V) :
    let rest := upper++exit::lower.reverse
    let socket := fun i : Fin (rest.length+1) => (entry::rest).get i
    (List.finRange (rest.length+1)).map (fun j => (socket j,socket (spineNext j))) =
      boundaryPairs entry exit upper lower := by
  let rest := upper++exit::lower.reverse
  dsimp only
  rw [boundaryPairs,←chain_cat,chain_zip]
  change _ = (entry::rest).zip (rest++[entry])
  apply List.ext_getElem
  · simp [rest,Nat.add_assoc]
  · intro i left right
    have hi : i<rest.length+1 := by simpa [rest] using left
    have read : ∀ j : Fin (rest.length+1),
        (entry::rest).get (spineNext j)=(rest++[entry]).get (j.cast (by simp)) := by
      intro j
      by_cases inside : j.val<rest.length
      · simp [spineNext,inside,List.getElem_append_left]
      · have last : j.val=rest.length := by omega
        simp [spineNext,inside,List.getElem_append_right,last]
    simpa [rest] using read ⟨i,hi⟩

theorem boundary_chains (entry exit : V) (upper lower : List V) :
    boundaryPairs entry exit upper lower=chainEdges entry upper exit ++
      (chainEdges entry lower exit).reverse.map Prod.swap := by rw [boundaryPairs,reverse_chain]

/-- On an arbitrary original slot, installing a new spoke splits the
first segment and preserves all previously installed segments. -/
theorem prepend_attachment (a b z : V) (installed : List V) :
    chainEdges a (installed++[z]).reverse b=(a,z)::chainEdges z installed.reverse b := by
  simp [chainEdges]

end DiceReduction.Plesnik.Layout
