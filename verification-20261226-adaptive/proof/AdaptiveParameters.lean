import AdaptiveMesh
import RecoveredComparison

/-! II228, II555 and II562–565. The constants precede R and K. -/
noncomputable section
namespace PaperII.Adaptive
open PaperI PaperII.CubicLocalComparison

def precision (c₁ lam K : ℝ) := c₁ * lam * (K^2)⁻¹
def bottom (b lam : ℝ) := b * Real.sqrt lam / (1+20)
def topRadius (b lam η : ℝ) := b * Real.sqrt lam / η

theorem parameter_bounds (CX C₀ R K b c₁ : ℝ) (hCX : 2 ≤ CX) (hC₀ : 2 ≤ C₀)
    (hR : 2 ≤ R) (hK : 1 ≤ K) (hb : 0 < b) (hb' : b ≤ 1) (hc : 0 < c₁) :
    let lam := cubicRegularization CX C₀ R K
    let η := cubicThreshold K
    let θ := precision c₁ lam K
    0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 0 < θ ∧ θ ≤ c₁ ∧
      0 < bottom b lam ∧ bottom b lam ≤ topRadius b lam η ∧ topRadius b lam η ≤ 1 ∧
      ((bins (bottom b lam) (topRadius b lam η)).card : ℝ) ≤
        (Real.log (1+20) + Real.log K / 3) / Real.log 2 + 1 := by
  let lam := cubicRegularization CX C₀ R K
  let η := cubicThreshold K
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hl : 0 < lam := cubicRegularization_pos _ _ _ _ hCX hC₀ hR hK
  have he : 0 < η := cubicThreshold_pos _ hK
  have he' : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num : -(1/3:ℝ) ≤ 0)
  have hs : Real.sqrt lam / η ≤ 1 :=
    (sqrt_lambda_over_threshold CX C₀ R K hCX hC₀ hR hK).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num))
  have hl' : lam ≤ 1 := by
    have hh : Real.sqrt lam ≤ 1 := (div_le_one he).mp hs |>.trans he'
    nlinarith [Real.sq_sqrt hl.le,Real.sqrt_nonneg lam]
  have hw : 0 < b * Real.sqrt lam := by positivity
  refine ⟨hl,he,he',mul_pos (mul_pos hc hl) (by positivity),?_,div_pos hw (by norm_num),?_,?_,?_⟩
  · exact (mul_le_of_le_one_right (mul_pos hc hl).le
      (inv_le_one_of_one_le₀ (one_le_pow₀ hK))).trans (mul_le_of_le_one_right hc.le hl')
  · exact div_le_div_of_nonneg_left hw.le he (by linarith : η ≤ 1+20)
  · unfold topRadius
    rw [mul_div_assoc]
    exact (mul_le_of_le_one_right hb.le hs).trans hb'
  · have hn : (-(1:ℝ)/3) = -(1/3:ℝ) := by ring
    simpa only [bottom, topRadius, cubicThreshold, hn] using
      bins_log_bound hw (by norm_num : (0:ℝ) ≤ 20) hK

theorem source_parameter (CX C₀ R K : ℝ) :
    cubicRegularization CX C₀ R K = sourceRegularization CX (K*C₀) R := by
  rw [cubicRegularization,sourceRegularization,div_eq_mul_inv,mul_assoc, mul_inv_rev K, mul_comm]

theorem uniform_cubic (U : Set PhysicalSpace) (hU : Bornology.IsBounded U)
    (CX C₀ : ℝ) (hCX : 2 ≤ CX) (hC₀ : 2 ≤ C₀) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ R K : ℝ, 2 ≤ R → K₀ ≤ K →
    ∀ P : CoefficientSpace 3, coefficientEuclideanNorm P ≤ 2*R → ∀ x ∈ U,
    ∀ B : PositiveFrame, (∀ E : PositiveFrame,
      FrameEnergy P x (cubicRegularization CX C₀ R K) B.val ≤
      FrameEnergy P x (cubicRegularization CX C₀ R K) E.val) → cubicSize P x B.val ≤ 20 := by
  obtain ⟨A,hA,hlog⟩ := minimizing_log_eigenvalues_bound 3 U hU CX hCX
  refine ⟨max 1 (6*A/(C₀*sourceLogScale CX 2)),le_max_left _ _,?_⟩
  intro R K hR hK P hP x hx B hB
  obtain ⟨hk,hlarge⟩ := max_le_iff.mp hK
  exact cubic_size_le_twenty_at_large_K P x B CX C₀ R K A hCX hC₀ hR hk hA hlarge
    hB (hlog R hR P hP x hx _ (cubicRegularization_pos _ _ _ _ hCX hC₀ hR hk).le B hB)

#print axioms parameter_bounds
#print axioms source_parameter
#print axioms uniform_cubic
