import CubicCube
import CubicUniform

/-! II210–214 and II716. Convert the annular norm estimate to the moment
on every shell with R ≥ 2. Its decay exponent depends only on p. -/
open PaperI PaperII.AdaptiveTail PaperII.CubicThresholds MeasureTheory Filter
noncomputable section
namespace PaperII.CubicSum

theorem cubic_moment (hQE : PublishedRealSemialgebraicity) (hLoj : PublishedCompactLojasiewicz)
    (a : PhysicalSpace → ℂ) (ha : SmoothCompactAmplitude a) (p : ℝ) (hp : 18 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      (∫ P in coefficientAnnulus 3 R, ‖amplitudeIntegral a P‖^p ∂coefficientMeasure 3) ≤
        C * R^(-((p-18)/6)) := by
  obtain ⟨M,hM,h⟩ := smooth_annular hQE hLoj a ha p hp
  obtain ⟨A,hA⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 2))
  have hA' : 0 < A := by linarith [(hA A le_rfl).2]
  have hp' : 0 < p := by linarith
  let t := -(alpha p/2)
  have ht : t ≤ 0 := by
    have hα : 0 < alpha p := div_pos (by linarith) (by positivity)
    unfold t
    linarith
  have he : t * p = -((p-18)/6) := by
    unfold t alpha
    field_simp
    ring
  let F : Phase → ℂ := amplitudeIntegral a
  let q := ENNReal.ofReal p
  have hq : q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp'
  have hm : MemLp F q (coefficientMeasure 3) := (cubic_smooth hQE hLoj a ha p hp).1
  let B := eLpNorm F q (coefficientMeasure 3)
  let L := max M (B.toReal / A^t)
  have hL : 0 < L := hM.trans_le (le_max_left _ _)
  refine ⟨L^p, Real.rpow_pos_of_pos hL _, ?_⟩
  intro R hR
  have hR' : 0 < R := by linarith
  have hr : shell R ≤ coefficientMeasure 3 := Measure.restrict_le_self
  have hn : eLpNorm F q (shell R) ≤ ENNReal.ofReal (L * R^t) := by
    rcases le_total A R with hlarge|hsmall
    · exact (hA R hlarge).1.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR'.le _)))
    have hb : B.toReal ≤ L * A^t :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hA' t)).mp (le_max_right _ _)
    calc
      _ ≤ B := eLpNorm_mono_measure F hr
      _ = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hm.2.ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal <| hb.trans <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hR' hsmall ht) hL.le
  rw [(hm.mono_measure hr).eLpNorm_eq_integral_rpow_norm hq ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp'.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hn
  have hi : 0 ≤ ∫ P, ‖F P‖^p ∂shell R :=
    integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  calc
    _ = ((∫ P, ‖F P‖^p ∂shell R)^p⁻¹)^p := (Real.rpow_inv_rpow hi hp'.ne').symm
    _ ≤ (L * R^t)^p := Real.rpow_le_rpow (Real.rpow_nonneg hi _) hn hp'.le
    _ = _ := by rw [Real.mul_rpow hL.le (by positivity), ← Real.rpow_mul hR'.le, he]

#print axioms cubic_moment

theorem cubic_theorem (hQE : PublishedRealSemialgebraicity) (hLoj : PublishedCompactLojasiewicz)
    (p : ℝ) (hp : 18 < p) :
    SmoothUniformBound 3 p ∧
    (∀ (a : PhysicalSpace → ℂ), SmoothCompactAmplitude a →
      MemLp (fun P : Phase => amplitudeIntegral a P) (ENNReal.ofReal p) (coefficientMeasure 3) ∧
      Integrable (fun P : Phase => ‖amplitudeIntegral a P‖^p) (coefficientMeasure 3)) ∧
    (0 < (p-18)/6 ∧ ∀ (a : PhysicalSpace → ℂ), SmoothCompactAmplitude a →
      ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
        (∫ P in coefficientAnnulus 3 R, ‖amplitudeIntegral a P‖^p ∂coefficientMeasure 3) ≤
          C * R^(-((p-18)/6))) ∧
    MemLp (fun P : Phase => cubeIntegral P) (ENNReal.ofReal p) (coefficientMeasure 3) ∧
    Integrable (fun P : Phase => ‖cubeIntegral P‖^p) (coefficientMeasure 3) :=
  ⟨cubic_uniform hQE hLoj p hp, fun a ha => cubic_smooth hQE hLoj a ha p hp,
    ⟨by linarith, fun a ha => cubic_moment hQE hLoj a ha p hp⟩, cubic_cube hQE hLoj p hp⟩

#print axioms cubic_theorem
end PaperII.CubicSum
