import SignedSheets

/-! I920. The middle complex ball has two units of additional radius.
On an arbitrary complex line through a point of the inner ball, use a
disk of radius 1/‖v‖. The zero direction is handled separately. -/
noncomputable section
namespace PaperI.Incidence
open Set Metric

theorem cap_line_derivative {f : OriginalComplexNullParameters → ℂ}
    {R A : ℝ} {p : OriginalComplexNullParameters}
    (hp : ‖p‖ ≤ R) (ha : 0 ≤ A)
    (hf : AnalyticOnNhd ℂ f (ball 0 (R+2))) (h : ∀ q ∈ ball 0 (R+2), ‖f q‖ ≤ A) :
    ‖iteratedFDeriv ℂ 1 f p‖ ≤ A := by
  rw [show (1:ℕ) = 0+1 from rfl,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero]
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hv' := norm_pos_iff.mpr hv
  let ρ := ‖v‖⁻¹
  have hρ : 0 < ρ := inv_pos.mpr hv'
  let g := fun z : ℂ => p + z • v
  have hg (z) : HasDerivAt g v z := by
    simpa only [one_smul] using ((hasDerivAt_id' z).smul_const v).const_add p
  have hs (z : ℂ) (hz : z ∈ closedBall 0 ρ) : g z ∈ ball 0 (R+2) := by
    rw [mem_closedBall,dist_zero_right] at hz
    rw [mem_ball,dist_zero_right]
    have hu : ‖z • v‖ ≤ 1 := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right hz hv'.le).trans_eq (inv_mul_cancel₀ hv'.ne')
    exact lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add hp hu)) (by linarith)
  have hfd : DifferentiableOn ℂ (f ∘ g) (closedBall 0 ρ) := by
    intro z hz
    exact ((hf _ (hs z hz)).differentiableAt.comp z (hg z).differentiableAt).differentiableWithinAt
  have hD := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
    (hfd.diffContOnCl_ball subset_rfl)
    (fun z hz => h _ (hs z (sphere_subset_closedBall hz)))
  have h₀ : HasDerivAt (f ∘ g) (fderiv ℂ f (g 0) v) 0 :=
    (hf _ (hs 0 (mem_closedBall_self hρ.le))).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (hg 0)
  rw [h₀.deriv,show g 0 = p by simp [g],div_eq_mul_inv,show ρ⁻¹ = ‖v‖ by exact inv_inv _] at hD
  exact hD

#print axioms cap_line_derivative
end PaperI.Incidence
