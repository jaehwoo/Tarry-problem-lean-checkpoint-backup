import State
noncomputable section
namespace PaperII.Regular

theorem uniform_lip {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 1 f) (R : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
    ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (hf.continuous_fderiv le_rfl).continuousOn
  refine ⟨max L 1, le_max_right _ _, fun x y hx hy => ?_⟩
  refine (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun p _ => hf.differentiable le_rfl p)
    (fun p hp => (hL p hp).trans (le_max_left L 1)) ?_ ?_
  · simpa [Metric.mem_closedBall] using hy
  · simpa [Metric.mem_closedBall] using hx

theorem unit_variation :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (F : Jet) (z : Shift), ‖F‖ ≤ 1 → ‖z‖ ≤ 1 →
      ‖pull F z - F‖ ≤ L * ‖z‖ := by
  obtain ⟨L,hL,hl⟩ := uniform_lip smooth_pull 1
  refine ⟨L,hL,fun F z hF hz => ?_⟩
  have h := hl (F,z) (F,0) (max_le hF hz) (max_le hF (by simp))
  simpa [pull_zero, Prod.norm_def, max_eq_right (norm_nonneg z)] using h

theorem jet_variation :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (F : Jet) (z : Shift) (A : ℝ),
      0 < A → ‖F‖ ≤ A → ‖z‖ ≤ 1 → ‖pull F z - F‖ ≤ L * A * ‖z‖ := by
  obtain ⟨L,hL,hl⟩ := unit_variation
  refine ⟨L,hL,fun F z A hA hF hz => ?_⟩
  have hu : ‖A⁻¹ • F‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA)]
    exact (inv_mul_le_iff₀ hA).mpr (by simpa using hF)
  have h := hl (A⁻¹ • F) z hu hz
  rw [pull_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA)] at h
  exact ((inv_mul_le_iff₀ hA).mp h).trans_eq (by ring)

theorem norm_le_norm_sub_add (x y : Jet) : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by
  simpa using norm_add_le (x-y) y

theorem jet_control :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (F : Jet) (z : Shift) (H K s : ℝ),
      1 ≤ H → 1 ≤ K → ‖F.1‖ ≤ H → ‖F.2‖ ≤ K → ‖z‖ ≤ s → s ≤ 1 →
      ‖pull F z - F‖ ≤ L * K * H * s ∧
      ‖pull F z‖ ≤ (L+1) * K * H ∧ ‖(pull F z).2‖ ≤ (L+1) * K := by
  obtain ⟨L,hL,hl⟩ := jet_variation
  refine ⟨L,hL,fun F z H K s hH hK hF hG hz hs => ?_⟩
  have hH' : 0 < H := by linarith
  have hK' : 0 < K := by linarith
  have B : ‖F‖ ≤ K * H := max_le (hF.trans (le_mul_of_one_le_left hH'.le hK))
      (hG.trans (le_mul_of_one_le_right hK'.le hH))
  have h := hl F z (K*H) (mul_pos hK' hH') B (hz.trans hs)
  have hL' : 0 ≤ L := by linarith
  refine ⟨h.trans ?_,?_,?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  · have hm := mul_le_of_le_one_right (show 0 ≤ L * (K*H) by positivity) (hz.trans hs)
    linarith [norm_le_norm_sub_add (pull F z) F]
  · let G : Jet := (0,F.2)
    have BG : ‖G‖ ≤ K := max_le (by simpa [G] using hK'.le) hG
    have hg := hl G z K hK' BG (hz.trans hs)
    have hm := mul_le_of_le_one_right (show 0 ≤ L * K by positivity) (hz.trans hs)
    have b : ‖pull G z‖ ≤ (L+1) * K := by linarith [norm_le_norm_sub_add (pull G z) G]
    exact (le_max_right ‖(pull G z).1‖ ‖(pull G z).2‖).trans b
