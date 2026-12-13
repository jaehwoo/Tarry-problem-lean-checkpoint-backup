import PaperILean.SourceCubeReduction
import PaperILean.SourceUniformBound
import PaperILean.LargerExponents

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace PaperI.UpperStrip

/-- In a fixed compact support, the exponent extension in I2930–2935
preserves a homogeneous estimate by the very same finite-order seminorm. -/
theorem smoothUniformBound_mono {k : ℕ} {p₀ p : ℝ} (h₀ : 0 < p₀)
    (hp₀ : p₀ ≤ p) (h : SmoothUniformBound k p₀) : SmoothUniformBound k p := by
  intro K hK
  obtain ⟨m,C,hC,hBound⟩ := h K hK
  let D := max C (physicalMeasure.real K)
  have hD : 0 ≤ D := hC.trans (le_max_left _ _)
  refine ⟨m,D,hD,?_⟩
  intro a ha hs
  let S := smoothSeminorm m a
  have hS : S ≠ ⊤ := smoothSeminorm_ne_top _ _ ha
  have hId : ENNReal.ofReal S.toReal = S := ENNReal.ofReal_toReal hS
  let B := ENNReal.ofReal D * S
  have hBn : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS
  have hsup (x : PhysicalSpace) : ‖a x‖ ≤ S.toReal :=
    norm_le_of_smoothSeminorm_le m a _ ENNReal.toReal_nonneg hId.ge x
  have hval (F : CoefficientSpace k) : ENNReal.ofReal ‖amplitudeIntegral a F‖ ≤ B := by
    have hmass := (amplitudeIntegral_norm_le_mass a F).trans
      (amplitude_mass_le_of_compact_support K hK a hs S.toReal hsup)
    have h' : ‖amplitudeIntegral a F‖ ≤ S.toReal * D := hmass.trans (mul_le_mul_of_nonneg_left (le_max_right C _) ENNReal.toReal_nonneg)
    simpa only [B, mul_comm S.toReal D, ENNReal.ofReal_mul hD, hId] using ENNReal.ofReal_le_ofReal h'
  have hnorm : eLpNorm (amplitudeIntegral a) (ENNReal.ofReal p₀) (coefficientMeasure k) ≤ B :=
    (hBound a ha hs).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (le_max_left C _)) _)
  have hp : 0 < p := h₀.trans_le hp₀
  let μ := coefficientMeasure k
  let f := @amplitudeIntegral k a
  have split (u : ℝ≥0∞) : u^p = u^(p-p₀)*u^p₀ := by
    conv_lhs => rw [show p = (p-p₀)+p₀ by ring]
    exact ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp₀) h₀.le
  apply (ENNReal.rpow_le_rpow_iff hp).mp
  calc
    eLpNorm f (ENNReal.ofReal p) μ ^ p =
        ∫⁻ F, ENNReal.ofReal ‖f F‖ ^ p ∂μ := eLpNorm_ofReal_rpow_eq_lintegral _ _ _ hp
    _ ≤ ∫⁻ F, B^(p-p₀)*ENNReal.ofReal ‖f F‖ ^ p₀ ∂μ := by
      apply lintegral_mono
      intro F
      change ENNReal.ofReal ‖f F‖ ^ p ≤ _
      rw [split]
      exact mul_le_mul_right' (ENNReal.rpow_le_rpow (hval F) (sub_nonneg.mpr hp₀)) _
    _ = B^(p-p₀) * eLpNorm f (ENNReal.ofReal p₀) μ ^ p₀ := by
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp₀) hBn), eLpNorm_ofReal_rpow_eq_lintegral _ _ _ h₀]
    _ ≤ B^(p-p₀)*B^p₀ := mul_le_mul_left' (ENNReal.rpow_le_rpow hnorm h₀.le) _
    _ = B^p := (split B).symm

/-- A short strip above the threshold suffices for each part of the upper
assertion at I91–97, including homogeneous seminorm dependence. -/
theorem upper_from_strip {k : ℕ} (hk : 1 ≤ k)
    (hstrip : ∀ p₀ : ℝ, (chi k : ℝ) + 3 < p₀ →
      p₀ < (chi k : ℝ) + 3 + 1 / 16 → SmoothUniformBound k p₀)
    {p : ℝ} (hp : (chi k : ℝ) + 3 < p) :
    MemLp (@cubeIntegral k) (ENNReal.ofReal p) (coefficientMeasure k) ∧
      (∀ a, SmoothCompactAmplitude a →
        MemLp (@amplitudeIntegral k a) (ENNReal.ofReal p) (coefficientMeasure k)) ∧
      SmoothUniformBound k p := by
  let t : ℝ := (chi k : ℝ) + 3
  let u := min ((p - t) / 2) (1 / 32)
  have ht : t < p := hp
  have hpos : 0 < u := lt_min (by linarith) (by norm_num)
  have hsmall : u ≤ (p - t) / 2 := min_le_left _ _
  have hcap : u ≤ 1 / 32 := min_le_right _ _
  have hstrip' := hstrip (t + u) (by change t < _; linarith) (by change _ < t + 1 / 16; linarith)
  have hchi : 0 ≤ (chi k : ℝ) := Nat.cast_nonneg _
  have htpos : 0 < t := by dsimp [t]; linarith
  have hU := smoothUniformBound_mono (by linarith : 0 < t + u) (by rw [add_comm, ← le_sub_iff_add_le]; exact hsmall.trans (half_le_self (sub_nonneg.mpr ht.le)) : t + u ≤ p) hstrip'
  refine ⟨cubeIntegral_memLp_of_smoothUniformBound k hk p (by linarith) hU (by linarith), ?_, hU⟩
  exact fun a ha => amplitudeIntegral_memLp_of_smoothUniformBound k p hU a ha

end PaperI.UpperStrip
