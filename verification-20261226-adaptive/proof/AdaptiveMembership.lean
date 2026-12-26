import AdaptivePass
import AdaptiveContinuous

open PaperI PaperII.DifferentialWeight
open scoped Matrix.L2OpNorm
noncomputable section
namespace PaperII.Adaptive

/-- II562, including intersection with the coefficient ball, and II567. -/
theorem membership {ι : Type*} (J : Finset ι) (j : ι → Label) (r₀ lam : ℝ) (hlam : 0 < lam)
    (η b δ D R : ℝ) (hη : 0 < η) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) :
    let sel := select J j r₀ (fun P i => passes lam hlam η b δ D (j i) P)
    (∀ i, MeasurableSet {P | i ∈ sel P}) ∧
    (∀ i, MeasurableSet {P | coefficientEuclideanNorm P ≤ 2*R ∧ i ∈ sel P}) ∧
    (∀ P, ∀ i ∈ sel P,
      ‖(minimizingFrame P (j i).c lam hlam).val⁻¹ * (j i).B.val‖ ≤ 3/2 ∧
      ‖(j i).B.val⁻¹ * (minimizingFrame P (j i).c lam hlam).val‖ ≤ 2 ∧
      D⁻¹ * radius lam hlam η b P (j i).c ≤ (j i).ρ ∧
      (j i).ρ ≤ D * radius lam hlam η b P (j i).c) := by
  have hm := select_measurable J j r₀ (fun P i => passes lam hlam η b δ D (j i) P)
    (fun i => (closed_passes lam hlam η b δ D hη (j i)).measurableSet)
  refine ⟨hm,fun i => ?_,?_⟩
  · exact (isClosed_le (continuous_coefficientEuclideanNorm 3) continuous_const).measurableSet.inter
      (hm i)
  · intro P i hi
    have h := (select_mem J j r₀ (fun P k => passes lam hlam η b δ D (j k) P) P hi).2
    obtain ⟨h₁,h₂⟩ := frameSelectionTest_relative_bounds δ hδ hδ' _ _ h.1
    exact ⟨h₁,h₂,h.2⟩

#print axioms membership
end PaperII.Adaptive
