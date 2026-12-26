import AdaptiveTest
import AdaptiveSelection

/-! II593. An approximation at x is transported to the nearest center.
The comparison assumption is about the exact minimizers at the two points.
The selected label, its two tests and the covering conclusion are outputs. -/
open PaperI PaperII.DifferentialWeight
open scoped Matrix.L2OpNorm
noncomputable section
namespace PaperII.Adaptive

/-- Small-displacement consequence of the cubic-dependent comparison.
The use of a representative C allows a right orthogonal adjustment. -/
def Movement (lam : ℝ) (hlam : 0 < lam) (η b D θ : ℝ)
    (P : CoefficientSpace 3) (x y : PhysicalSpace) : Prop :=
  physicalEuclideanNorm (((minimizingFrame P x lam hlam).val⁻¹).mulVec (y - x)) ≤
    4 * θ * radius lam hlam η b P x →
  (∃ C : PositiveFrame,
    (∀ E : PositiveFrame, FrameEnergy P y lam C.val ≤ FrameEnergy P y lam E.val) ∧
    ‖(minimizingFrame P x lam hlam).val⁻¹ * C.val - 1‖ ≤ θ) ∧
  radius lam hlam η b P y ≤ D / 2 * radius lam hlam η b P x ∧
  radius lam hlam η b P x ≤ D / 2 * radius lam hlam η b P y

theorem passing_core_of_disp (lam : ℝ) (hlam : 0 < lam) (η b D θ r₀ : ℝ)
    (P : CoefficientSpace 3) (x : PhysicalSpace) (j : Label)
    (hD : 0 < D) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 28) (hθr : θ ≤ r₀) (hρ : 0 < j.ρ)
    (hround : ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q * Q.transpose = 1 ∧ Q.det = 1 ∧
      ‖j.B.val⁻¹ * ((minimizingFrame P x lam hlam).val * Q) - 1‖ ≤ 5 * θ)
    (hr : radius lam hlam η b P x ≤ j.ρ ∧ j.ρ ≤ 2 * radius lam hlam η b P x)
    (hnear : x ∈ frameBall j.c (θ*j.ρ) j.B.val)
    (hdisp : physicalEuclideanNorm (((minimizingFrame P x lam hlam).val⁻¹).mulVec (j.c-x)) ≤
      4 * θ * radius lam hlam η b P x)
    (hm : Movement lam hlam η b D θ P x j.c) :
    passes lam hlam η b (14*θ) D j P ∧ x ∈ core r₀ j := by
  let B := minimizingFrame P x lam hlam
  obtain ⟨Q,hQ,hdet,herr⟩ := hround
  obtain ⟨⟨C,hmin,hcmp⟩,hlo,hhi⟩ := hm hdisp
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · apply (frameSelectionTest_minimizer_representative P j.c lam hlam C j.B hmin _).mp
    exact frameSelectionTest_of_adjusted_relative_error (14*θ) (by positivity) (by linarith)
      C j.B Q hQ hdet (moved_frame_relative_error B j.B C Q hQ θ hθ.le hθ' herr hcmp)
  · rw [inv_mul_eq_div, div_le_iff₀ hD, mul_comm]
    have hx : 0 ≤ radius lam hlam η b P x := by linarith [hr.2]
    exact hlo.trans (mul_le_mul (by linarith) hr.1 hx hD.le)
  · linarith [hr.2]
  · rw [core, carrier_ball _ _ hρ]
    exact frameBall_mono_radius j.c j.B _ _ (mul_pos hθ hρ)
      (mul_le_mul_of_nonneg_right hθr hρ.le) hnear

#print axioms passing_core_of_disp
end PaperII.Adaptive
