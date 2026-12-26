import PhysicalTypes
import PhysicalVolume
import WindowCatalogue

/-! S132 and S720. Both estimates use the parent set and containing
windows which also occur in the overlap bound. -/
noncomputable section
open PaperI.PlanarReconstruction PaperI.PlanarRegularized MeasureTheory
open scoped Classical
namespace PaperI.PlanarPacket.Projected
open Retained

variable {κ η R ζ D M h a b CX A L K : ℝ} {T : Finset Label} {k : Label}

theorem actual_state_count (hg : SourceCatalogueGeometry κ η R ζ)
    (ht : ((a,b),k) ∈ types κ η R ζ D T M h) (ha : 0 < a)
    {eps c₁ c₂ : ℝ} (hz : ζ = c₂*(c₁*(eps/(Real.log (CX*R))^2))) :
    ((parentsAt (κ/(2*R)) η ζ a b).card : ℝ) ≤
      (576*Real.pi/(η/240)*(c₂*c₁*eps)⁻¹^2)*(sourceLogScale CX R)^4*(a/b)⁻¹*(a*b)⁻¹ := by
  refine le_trans (Nat.cast_le.mpr ?_) (type_state_log hg ht ha hz)
  exact Finset.card_le_card_of_injOn Subtype.val (fun _ hi => parentsAt_mem hi)
    Subtype.val_injective.injOn

theorem type_volume (hg : SourceCatalogueGeometry κ η R ζ)
    (ht : ((a,b),k) ∈ types κ η R ζ D T M h) (ha : 0 < a)
    (he : Enlarged T M (1/4) h A) (hA : 0 ≤ A) (hL : 0 ≤ L) (hK : 0 ≤ K)
    {i : Catalogue (κ/(2*R)) η ζ} (hi : i ∈ parentsAt (κ/(2*R)) η ζ a b) :
    volume {ξ | occurs (κ/(2*R)) η ζ R L K h k ξ i} ≤
      ENNReal.ofReal ((576*2^9*L^2*A^7) * K^2 * (a*b)^(-10 : ℤ)) := by
  obtain ⟨_,hab,_,_,hk⟩ := type_axes hg ht
  let l := κ/(2*R)
  have hax : catalogueAxes l (η/240) i.val = (a,b) := (Finset.mem_filter.mp hi).2
  have hdet : (catalogueFrame l (η/240) (η/240) i.val).det = a*b := by
    have e : (catalogueFrame l (η/240) (η/240) i.val).det =
        (catalogueAxes l (η/240) i.val).1 * (catalogueAxes l (η/240) i.val).2 :=
      (hg.1 i.val i.property).2.2.2.2.1
    rw [e,hax]
  have hp := (mul_pos ha (ha.trans_le hab)).trans_eq hdet.symm
  rw [← hdet]
  exact raw_window_volume he hk hA hL hK (catalogueCenter l (η/240) (η/240) ζ i.val)
    _ hp _ (fun _ hm => hm.2)

#print axioms actual_state_count
#print axioms type_volume
end PaperI.PlanarPacket.Projected
