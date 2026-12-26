import CapCauchy
import CapFrames

/-! I917–924. The analytic normal correction is small on the middle
ball. Its first derivative on the smaller ball obeys the same bound.
The carrier comparison is consequently uniform in the original anchor. -/
noncomputable section
namespace PaperI.Incidence
open Set Metric BoundedCharacteristic FullParentCore FullParentCore.Planar

theorem cap_correction {k n : ℕ} {F G : CoefficientSpace k} {r B γ H M δ Ca Cp τ a : ℝ}
    {q : PhysicalSpace} {C : PositiveFrame} {e : Fin 3 → ℝ}
    {b d : OriginalComplexNullParameters → ℂ} (hH : 1 ≤ H) (hM : 0 ≤ M)
    (hx : OriginalModelBoxResult F G n 2 r B γ H M δ Ca Cp τ q C e a b d)
    (p : OriginalRealNullParameters) (hp : p ∈ ball 0 (20*M)) :
    ‖originalModelBoxCorrection b d p‖ ≤ 1 := by
  let L := originalModelBoxNormalBound k n H M
  let R := originalModelBoxMiddleRadius M
  have hL : 1 ≤ L := originalModelBoxPolynomialBound_one_le k (n+2) H _ hH
    (by unfold originalModelBoxOuterRadius; positivity)
  have hsq := one_le_pow₀ hH (n:=2)
  have hn : originalModelBoxNormalRadius H L ≤ 1/8 := by
    unfold originalModelBoxNormalRadius
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [hsq, le_mul_of_one_le_right (by positivity : 0 ≤ 8*H^2) hL])
  have hs : originalModelBoxSlopeRadius H ≤ 1/16 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hsq])
  have hb (x) (hx' : x ∈ ball 0 R) : ‖b x‖ ≤ 1/8 :=
    (hx.normal_slope_on_neighborhood _ hx').2.2.1.le.trans hn
  have hp' : p ∈ ball 0 R :=
    ball_subset_ball (by unfold R originalModelBoxMiddleRadius; linarith) hp
  have he : originalNullRealEmbedding p ∈ ball 0 R := by
    simpa only [mem_ball,dist_zero_right,originalNullRealEmbedding_norm] using hp'
  have hnorm : ‖originalNullRealEmbedding p‖ ≤ 20*M := by
    rw [originalNullRealEmbedding_norm]
    rw [mem_ball,dist_zero_right] at hp
    exact hp.le
  have h₁ := cap_line_derivative hnorm (by norm_num : (0:ℝ) ≤ 1/8) hx.normal_analytic_middle hb
  have hd := (hx.normal_slope_on_neighborhood _ he).2.2.2.2.2.2.1.le.trans hs
  exact (originalModelBox_correction_bound b d R (1/8) (1/16) p hp' (by norm_num) (by norm_num)
    (by norm_num) hx.normal_analytic_middle (hb _ he) h₁ hd).trans (by norm_num)

theorem cap_model {k n : ℕ} {F G : CoefficientSpace k} {r B γ H M δ Ca Cp τ a : ℝ}
    {q : PhysicalSpace} {C : PositiveFrame} {e : Fin 3 → ℝ}
    {b d : OriginalComplexNullParameters → ℂ} (hH : 1 ≤ H) (hM : 0 ≤ M)
    (hr : |r| ≤ H) (hB : |B| ≤ H) (hγ : |γ| ≤ H)
    (hx : OriginalModelBoxResult F G n 2 r B γ H M δ Ca Cp τ q C e a b d)
    (p : OriginalRealNullParameters) (hp : p ∈ ball 0 (20*M)) :
    ‖originalModelBoxActualFrame r B γ b d p‖ ≤ originalModelBoxFrameBound H M :=
  (originalModelBox_frame_bounds r B γ H M hH hM hr hB hγ b d p (by rw [mem_ball,dist_zero_right] at hp; exact hp.le)
    (cap_correction hH hM hx p hp)).1

#print axioms cap_model
end PaperI.Incidence
