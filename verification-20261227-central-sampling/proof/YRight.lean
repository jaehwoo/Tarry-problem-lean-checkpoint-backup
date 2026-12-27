import YTransfer
import DSection
import YFullMap
noncomputable section
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.YChart.Swap

attribute [local instance] PaperII.DChart.instDecidableEqMonomialIndex_dSampleData

def rightOp (r : ℝ) : Op := (upperOp (shearGp (-r))).comp (exchangeMap 4)
def leftOp (r : ℝ) : Op := (exchangeMap 4).comp (upperOp (shearGp r))

theorem left_det (r : ℝ) : |LinearMap.det (leftOp r)| = 1 := by
  have hd : (originalUpperLinearMatrix (shearGp r)).det = 1 := by
    simp [originalUpperLinearMatrix, Matrix.det_fin_three]
  rw [leftOp,LinearMap.det_comp,abs_mul,exchange_det,upperOp,affineCoefficientMap_abs_det,
    hd,abs_one,one_pow,one_mul]

theorem shear_bound {r T : ℝ} (h : |r| ≤ T) : ‖shearGp r‖ ≤ T := by
  have ht := (abs_nonneg r).trans h
  apply (pi_norm_le_iff_of_nonneg ht).mpr
  intro i
  fin_cases i <;> simp [shearGp,ht,h]

theorem right_norm :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T r : ℝ, 1 ≤ T → |r| ≤ T → ∀ F : CoefficientSpace 4,
      let D := C*(6*T)^8
      coefficientEuclideanNorm (rightOp r F) ≤ D * coefficientEuclideanNorm F ∧
      coefficientEuclideanNorm F ≤ D * coefficientEuclideanNorm (rightOp r F) := by
  obtain ⟨C,hC,hc⟩ := originalUpperCoefficient_polynomial_bound 4
  refine ⟨C,hC,?_⟩
  intro T r hT hr F D
  have ht : 0 ≤ T := by linarith
  have h (G : CoefficientSpace 4) (s : ℝ) (hs : |s| ≤ T) :
      coefficientEuclideanNorm (originalUpperCoefficientPullback G (shearGp s)) ≤
      D * coefficientEuclideanNorm G := by
    refine (hc T ht G _ (shear_bound hs)).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith))
      (Real.sqrt_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have heq : originalUpperCoefficientPullback (rightOp r F) (shearGp r) =
      exchangeMap 4 F := by
    change originalUpperCoefficientPullback
      (originalUpperCoefficientPullback (exchangeMap 4 F) (shearGp (-r))) _ = _
    have hz : originalUpperAffineComp (shearGp (-r)) (shearGp r) = 0 := by
      funext i
      fin_cases i <;> simp [shearGp,originalUpperAffineComp]
    rw [originalUpperCoefficientPullback_comp,hz,DChart.at_zero]
  have hu := h (exchangeMap 4 F) (-r) (by rwa [abs_neg])
  have hv := h (rightOp r F) r hr
  rw [heq,exchange_norm] at hv
  rw [exchange_norm] at hu
  exact ⟨hu,hv⟩

#print axioms left_det
#print axioms shear_bound
#print axioms right_norm
end PaperII.YChart.Swap

