import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace PaperII.Corridor.Tests

-- Constant residual and unit transverse derivative on a unit time interval.
theorem unit_forward : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp

theorem unit_backward : (∫ _ in (1 : ℝ)..0, (1 : ℝ)) = -1 := by simp

theorem old_bound_fails : ¬ (|(∫ _ in (1 : ℝ)..0, (1 : ℝ))| ≤
    (1 : ℝ) * ∫ _ in (1 : ℝ)..0, |(1 : ℝ)|) := by norm_num

/-- The obstruction persists for arbitrarily short backward steps on the stationary flow. -/
theorem old_bound_fails_for_any_backward_step {z z₀ : ℝ} (hz : z < z₀) :
    ¬ (|z₀ - z| ≤ (1 : ℝ) * ∫ _ in z₀..z, |(1 : ℝ)|) := by
  simp only [abs_of_pos (sub_pos.mpr hz), abs_one, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, one_mul, not_le]
  linarith

theorem corrected_backward_sharp : |(∫ _ in (1 : ℝ)..0, (1 : ℝ))| =
    (1 : ℝ) * ∫ _ in (min (0 : ℝ) 1)..(max (0 : ℝ) 1), |(1 : ℝ)| := by norm_num

theorem zero_time (f : ℝ → ℝ) (t : ℝ) : (∫ s in t..t, f s) = 0 := by simp

end PaperII.Corridor.Tests
