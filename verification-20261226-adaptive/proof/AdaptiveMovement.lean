import AdaptivePass
import AdaptiveClose
import RecoveredComparison

/-! II593. The precise displacement required by the nearest-center
argument follows from the cubic-dependent minimizer comparison. -/
open PaperI PaperII.CubicLocalComparison
open scoped Matrix.L2OpNorm
noncomputable section
namespace PaperII.Adaptive

theorem radius_eq (P : CoefficientSpace 3) (x : PhysicalSpace) (B : PositiveFrame)
    (lam : ℝ) (hlam : 0 < lam) (η b : ℝ)
    (hm : ∀ E : PositiveFrame, FrameEnergy P x lam B.val ≤ FrameEnergy P x lam E.val) :
    adaptiveRadius P x B b lam η = radius lam hlam η b P x := by
  rw [adaptiveRadius, radius, cubic_size_eq_jet, minimizingNorm_eq lam hlam 3 (P,x) B hm]

theorem movement_of_comparison {lam : ℝ} {hlam : 0 < lam} {η b D θ : ℝ}
    (hη : 0 < η) (hb : 0 < b) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (h₀ : 4*b ≤ localComparisonConstant) (h₁ : 4*93312*b ≤ 1)
    (hD : 2*5832 ≤ D) (P : CoefficientSpace 3) (x y : PhysicalSpace) :
    Movement lam hlam η b D θ P x y := by
  intro hd
  let B := minimizingFrame P x lam hlam
  have hmin := minimizingFrame_is_minimum P x lam hlam
  have hN : 0 ≤ cubicSize P x B.val := by
    rw [cubic_size_eq_jet]
    exact jetTensorHSNorm_nonneg ..
  rw [← radius_eq P x B lam hlam η b hmin] at hd
  obtain ⟨hd',herr⟩ := displacement hb (by norm_num : (0:ℝ) < 93312) hθ hθ'
    (Real.sqrt_pos.mpr hlam) hη hN h₀ h₁ hd
  obtain ⟨C,hC,hf,hg,herr'⟩ := cubic_minimizer_comparison P x y lam η hlam hη B hmin hd'
  have h := radius_comparison P x y B C hb hlam hη hf hg
  rw [radius_eq P x B lam hlam η b hmin, radius_eq P y C lam hlam η b hC] at h
  have hs : (5832:ℝ) ≤ D / 2 := by linarith
  have hp (z : PhysicalSpace) : 0 ≤ radius lam hlam η b P z :=
    div_nonneg (mul_nonneg hb.le (Real.sqrt_nonneg _))
      (add_nonneg hη.le (jetTensorHSNorm_nonneg P z (minimizingFrame P z lam hlam).val 3))
  exact ⟨⟨C,hC,herr'.trans herr⟩,h.1.trans (mul_le_mul_of_nonneg_right hs (hp x)),
    h.2.trans (mul_le_mul_of_nonneg_right hs (hp y))⟩

#print axioms radius_eq
#print axioms movement_of_comparison
end PaperII.Adaptive
