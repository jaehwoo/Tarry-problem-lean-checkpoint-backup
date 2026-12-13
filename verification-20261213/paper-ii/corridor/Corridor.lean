import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open Set MeasureTheory

namespace PaperII.Corridor

/-- The bound for a scalar weighted interval integral in either orientation. -/
theorem abs_weighted_integral_le {α J : ℝ → ℝ} {z₀ z K₀ : ℝ}
    (hα : IntervalIntegrable α volume z₀ z)
    (hJα : IntervalIntegrable (fun τ => J τ * α τ) volume z₀ z)
    (hJ : ∀ τ ∈ uIcc z₀ z, |J τ| ≤ K₀) :
    |(∫ τ in z₀..z, J τ * α τ)| ≤ K₀ * ∫ τ in (min z z₀)..(max z z₀), |α τ| := by
  have ordered {a b : ℝ} (hab : a ≤ b) (ha : IntervalIntegrable α volume a b)
      (hw : IntervalIntegrable (fun τ => J τ * α τ) volume a b)
      (hb : ∀ τ ∈ Icc a b, |J τ| ≤ K₀) :
      |(∫ τ in a..b, J τ * α τ)| ≤ K₀ * ∫ τ in a..b, |α τ| := by
    calc
      _ ≤ ∫ τ in a..b, |J τ * α τ| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ τ in a..b, K₀ * |α τ| := by
        apply intervalIntegral.integral_mono_on hab hw.abs (ha.abs.const_mul K₀)
        intro τ hτ
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hb τ hτ) (abs_nonneg _)
      _ = _ := intervalIntegral.integral_const_mul _ _
  rcases le_total z₀ z with hf | hb
  · simpa only [min_eq_right hf, max_eq_left hf] using
      ordered hf hα hJα (by simpa only [uIcc_of_le hf] using hJ)
  · rw [intervalIntegral.integral_symm z z₀, abs_neg, min_eq_left hb, max_eq_right hb]
    exact ordered hb hα.symm hJα.symm (by simpa only [uIcc_of_ge hb] using hJ)

/-- Every point of the characteristic launched at `(a,τ)` up to height `z` lies in `E`.
The plane coordinates are `(horizontal coordinate, height)`. -/
def SegmentIn (E : Set (ℝ × ℝ)) (Φ : ℝ → ℝ → ℝ → ℝ) (z τ a : ℝ) : Prop :=
  ∀ s ∈ uIcc τ z, (Φ s τ a, s) ∈ E

/-- The derivative in the initial horizontal coordinate, at the actual seed point. -/
noncomputable abbrev seedJacobian (Φ : ℝ → ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (z τ : ℝ) : ℝ :=
  deriv (Φ z τ) (γ τ)

/-- A transverse derivative and its bound are available on each contained seed characteristic. -/
def JacobianOnContained (E : Set (ℝ × ℝ)) (Φ : ℝ → ℝ → ℝ → ℝ) (γ : ℝ → ℝ)
    (z₀ z K₀ : ℝ) : Prop :=
  ∀ τ ∈ uIcc z₀ z, SegmentIn E Φ z τ (γ τ) →
    ∃ j : ℝ, HasDerivAt (Φ z τ) j (γ τ) ∧ |j| ≤ K₀

theorem JacobianOnContained.bound {E : Set (ℝ × ℝ)} {Φ : ℝ → ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ} {z₀ z K₀ : ℝ} (hjac : JacobianOnContained E Φ γ z₀ z K₀)
    (hcontained : ∀ τ ∈ uIcc z₀ z, SegmentIn E Φ z τ (γ τ)) :
    ∀ τ ∈ uIcc z₀ z, |seedJacobian Φ γ z τ| ≤ K₀ := by
  intro τ hτ
  obtain ⟨j, hd, hj⟩ := hjac τ hτ (hcontained τ hτ)
  simpa only [seedJacobian, hd.deriv] using hj

/-- Paper II, line 4423, from the ordinary integrable identity at line 4431. -/
theorem comparison_of_variation {E : Set (ℝ × ℝ)} {Φ : ℝ → ℝ → ℝ → ℝ}
    {γ α : ℝ → ℝ} {z₀ z K₀ : ℝ}
    (hcontained : ∀ τ ∈ uIcc z₀ z, SegmentIn E Φ z τ (γ τ))
    (hjac : JacobianOnContained E Φ γ z₀ z K₀)
    (hα : IntervalIntegrable α volume z₀ z)
    (hJα : IntervalIntegrable (fun τ => seedJacobian Φ γ z τ * α τ) volume z₀ z)
    (hvar : γ z - Φ z z₀ (γ z₀) = ∫ τ in z₀..z, seedJacobian Φ γ z τ * α τ) :
    |Φ z z₀ (γ z₀) - γ z| ≤ K₀ * ∫ τ in (min z z₀)..(max z z₀), |α τ| := by
  rw [abs_sub_comm, hvar]
  exact abs_weighted_integral_le hα hJα (hjac.bound hcontained)

/-- The differential form of the identity supplies weighted integrability as well as the
identity. Continuity is required up to the endpoints, differentiability only in the interior. -/
theorem variation_of_seed_derivative {G α J : ℝ → ℝ} {z₀ z K₀ : ℝ}
    (hc : ContinuousOn G (uIcc z₀ z)) (hα : IntervalIntegrable α volume z₀ z)
    (hJ : ∀ τ ∈ uIcc z₀ z, |J τ| ≤ K₀)
    (hd : ∀ τ ∈ Ioo (min z₀ z) (max z₀ z), HasDerivAt G (J τ * α τ) τ) :
    IntervalIntegrable (fun τ => J τ * α τ) volume z₀ z ∧
    G z - G z₀ = ∫ τ in z₀..z, J τ * α τ := by
  have hmem : ∀ᵐ τ ∂volume.restrict (uIoc z₀ z), τ ∈ Ioo (min z₀ z) (max z₀ z) := by
    rw [uIoc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hmeas := (measurable_deriv G).aestronglyMeasurable
    (μ := volume.restrict (uIoc z₀ z))
  have hi : IntervalIntegrable (fun τ => J τ * α τ) volume z₀ z := by
    apply (hα.abs.const_mul K₀).mono_fun'
    · exact hmeas.congr (hmem.mono fun τ hτ => (hd τ hτ).deriv)
    · filter_upwards [hmem] with τ hτ
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hJ τ (Ioo_subset_Icc_self hτ)) (abs_nonneg _)
  exact ⟨hi, (intervalIntegral.integral_eq_sub_of_hasDeriv_right hc
    (fun τ hτ => (hd τ hτ).hasDerivWithinAt) hi).symm⟩

end PaperII.Corridor
