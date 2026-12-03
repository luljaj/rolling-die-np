import DiceReduction.PlesnikSurfaceOrientation
import DiceReduction.PlesnikHubVertices

namespace DiceReduction.Plesnik.Layout
open Graph Graph.Rotation
attribute [local irreducible] routedProgram hubPiece hubPlacement

/-- One direction on every dart of the assembled surface. Hub row reflection
leaves the original terminal and internal edge directions intact. -/
def surfaceOut {F : Formula n} (s : SpokeData F) : SurfaceDart s→Bool
  | .inl d => realOut F d
  | .inr ⟨i,z⟩ => !((hubPlacement s i).unseg z).2

theorem hub_internal_polarity {F : Formula n} (s : SpokeData F) (h : HubIndex F)
    (e : Fin (hubEdgeCount F h)) (b : Bool) :
    surfaceOut s (hubInternalDart s h e b)=!b := by
  change Bool.not ((hubPlacement s h).unseg ((hubPlacement s h).seg (e,b))).2 = _
  rw [(hubPlacement s h).left]

theorem surface_mate_polarity {F : Formula n} (s : SpokeData F) (d : SurfaceDart s) :
    surfaceOut s ((surface s).mate d)=!surfaceOut s d := by
  rcases d with x|⟨i,z⟩
  · rw [surface_real_mate];exact real_mate_polarity F x
  · let w := hubPlacement s i
    obtain ⟨p,hp⟩ : ∃ p : Fin (hubEdgeCount F i) × Bool, w.seg p = z :=
      ⟨w.unseg z,w.right z⟩
    rcases p with ⟨e,b⟩
    subst z
    change surfaceOut s ((surface s).mate (hubInternalDart s i e b))=!(surfaceOut s (hubInternalDart s i e b))
    rw [surface_mate_hubInternalDart,hub_internal_polarity,hub_internal_polarity]

end DiceReduction.Plesnik.Layout
