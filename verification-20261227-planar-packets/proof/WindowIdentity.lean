import WindowTypes
import PacketSeries

/-! S125, S137–145, S711–720. The original half-open mask is kept
inside each packet. Only the exterior indicator uses the enlarged cell.
The type fixes both actual axes, so its physical volume is their product. -/
noncomputable section
open PaperI PaperI.PlanarReconstruction Finset
open scoped Classical
namespace PaperI.PlanarPacket.Projected
open Retained

def typeFormula (κ η R ζ D : ℝ) (T : Finset Label) (M h L K ρ H Berr : ℝ)
    (ψ : Catalogue (κ/(2*R)) η ζ → Plane → ℝ) (f : Plane → ℂ) (ξ : Fin 9 → ℝ) : Prop :=
  let l := κ/(2*R)
  let x := fun j : Catalogue l η ζ => catalogueCenter l (η/240) (η/240) ζ j.val
  let B := fun j : Catalogue l η ζ => catalogueFrame l (η/240) (η/240) j.val
  let F := fun j => planarRawParentIntegral f (ψ j) ξ
  let E := fun j k => packetValue h k (x j) (B j) ξ (F j)
  (∃ e : ℂ, ‖e‖ ≤ Berr ∧
    planarRawAmplitudeIntegral f ξ =
      (∑ t ∈ types κ η R ζ D T M h, ∑ j ∈ parentsAt l η ζ t.1.1 t.1.2,
        masked (occurs l η ζ R L K h t.2 ξ j) (E j t.2)) + e) ∧
  (∀ t ∈ types κ η R ζ D T M h, ∀ j ∈ parentsAt l η ζ t.1.1 t.1.2,
    let V := t.1.1 * t.1.2
    ‖E j t.2‖ ≤ H*(ρ^2*V) ∧ H*(ρ^2*V) ≤ H*V) ∧
  ∀ {I : Type} [Fintype I] (φ : I → Plane → ℝ),
    (∀ i, Continuous (φ i)) → (∀ u ∈ tsupport f, ∑ i, φ i u = 1) →
    (∀ i, ∑ j, planarRawFineParentIntegral f (φ i) (ψ j) ξ =
      planarRawAmplitudeIntegral (fun u => f u * (φ i u : ℂ)) ξ) ∧
    (∀ j, ∑ i, planarRawFineParentIntegral f (φ i) (ψ j) ξ = F j) ∧
    ∀ j k, E j k = ∑ i, packetValue h k (x j) (B j) ξ
      (planarRawFineParentIntegral f (φ i) (ψ j) ξ)

theorem type_reconstruction {κ η R ζ D : ℝ} {T : Finset Label} {M h L K ρ H Berr : ℝ}
    {ψ : Catalogue (κ/(2*R)) η ζ → Plane → ℝ} {f : Plane → ℂ} {ξ : Fin 9 → ℝ}
    (hκ : 0 < κ) (hη : 0 < η) (hR : 2 ≤ R)
    (hg : SourceCatalogueGeometry κ η R ζ)
    (hp : let l := κ/(2*R)
          let x := fun j : Catalogue l η ζ => catalogueCenter l (η/240) (η/240) ζ j.val
          let B := fun j : Catalogue l η ζ =>
            cataloguePositiveFrame l η (div_pos hκ (by linarith)) hη j.val
          let p := fun j : Catalogue l η ζ => catalogueAxes l (η/240) j.val
          packetFormula T M h D R L K ρ H Berr x B ψ (fun j => (p j).1) (fun j => (p j).2) f ξ) :
    typeFormula κ η R ζ D T M h L K ρ H Berr ψ f ξ := by
  obtain ⟨⟨e,he,heq⟩,hb,hfine⟩ := hp
  unfold typeFormula
  intro l x B F E
  refine ⟨⟨e,he,?_⟩,?_,hfine⟩
  · exact heq.trans (congrArg (fun z => z+e) (regroup κ η R ζ D T M h
      (fun j k => masked (occurs l η ζ R L K h k ξ j) (E j k))))
  · intro t _ j hj V
    have hdet : (B j).det = V := by
      have h := (hg.1 j.val j.property).2.2.2.2.1
      have ha : catalogueAxes (κ/(2*R)) (η/240) j.val = (t.1.1,t.1.2) :=
        (Finset.mem_filter.mp hj).2
      rw [ha] at h
      exact h
    rw [← hdet]
    exact hb j t.2

#print axioms type_reconstruction
end PaperI.PlanarPacket.Projected
