import PaperILean.CompleteCoefficientPointDisintegration

/-! For I2540–2546 split the joint incidence by rounded atlas tags, then
divide by the original common good area once. -/

namespace PaperI.OrderMIncidence

open MeasureTheory Set OrderMSlice NormalFibers OriginalHaarWindowMeasures
open scoped BigOperators ENNReal
noncomputable section

def jointPointFactorOutput {k m : ℕ} {chart : Chart} {hm : 2 ≤ m} {hk : m+1 ≤ k}
    (X : PointFactorInputs k m chart hm hk) : ℝ≥0∞ :=
  (X.multiplicity : ℝ≥0∞) * ENNReal.ofReal X.lowerJacobian⁻¹ *
    volume X.outputBox * X.candidateArea

theorem joint_point_factor_image {k m : ℕ} {chart : Chart} {hm : 2 ≤ m} {hk : m+1 ≤ k}
    (X : PointFactorInputs k m chart hm hk) (hW : MeasurableSet X.originalWindow)
    (B : ℝ) (hB : 0 ≤ B)
    (hbounded : ∀ p ∈ X.S, coefficientEuclideanNorm (zeroNormal _ p.1.1) ≤ B)
    (C : ℝ≥0∞)
    (hHaar : ∀ J g₀, subgroupHaar (activeSubgroup chart)
      (orbitCosetWindow (activeSubgroup chart) X.originalWindow J g₀
        (if chart = .null then false else true)) ≤ C) :
    volume (haarIncidence chart (rowIndex chart hm hk) '' X.S) ≤
      ENNReal.ofReal (4 * (k.factorial : ℝ)^4 * B^4) * C * jointPointFactorOutput X := by
  let r := rowIndex chart hm hk
  have hH u (hu : u ∈ X.freeSet) v (hv : v ∈ X.candidate) :
      (volume : Measure FrameSpace) {w | ((u,w),v) ∈ X.S} ≤ C := by
    have hsub : {w | ((u,w),v) ∈ X.S} ⊆ {w |
      originalUpperCoefficientPullback (zeroNormal r u)
        (originalUpperAffineInv (haarFrame chart w v)) ∈ X.originalWindow} := by
      intro w hw
      have h := X.originalAdmissible ((u,w),v) (show ((u,w),v) ∈ X.S from hw)
      rw [haarIncidence_coefficients] at h
      exact h
    exact (measure_mono hsub).trans (haar_frame_window_le chart X.originalWindow hW _ v C (hHaar _))
  have hf := measure_preimage_le_of_det_and_multiplicity volume X.measurableFreeSet
    X.measurableOutputBox X.outputBoxContains X.outputSmooth X.lowerJacobian_pos
    X.determinantBound X.multiplicity X.multiplicityBound
  have hs := parameter_measure_le r X.S X.measurableS X.freeSet X.measurableFreeSet
    X.candidate X.measurableCandidate C X.fullSliceBound X.pointsInCandidate hH
  have hfS : volume X.S ≤ jointPointFactorOutput X * C := by
    calc
      _ ≤ volume X.freeSet * volume X.candidate * C := hs
      _ ≤ (ENNReal.ofReal X.lowerJacobian⁻¹ * (X.multiplicity:ℝ≥0∞) * volume X.outputBox) *
          X.candidateArea * C := by gcongr; exact X.candidateArea_upper
      _ = _ := by unfold jointPointFactorOutput; ac_rfl
  calc
    _ ≤ ∫⁻ p in X.S, coefficientWeight chart m (zeroNormal r p.1.1) :=
      haar_image_measure_le chart hm hk X.S X.measurableS X.regularGraph
    _ ≤ ENNReal.ofReal (4 * (k.factorial : ℝ)^4 * B^4) * volume X.S :=
      weight_integral_le chart hm hk X.S X.measurableS B hB hbounded X.regularGraph
    _ ≤ _ := (mul_le_mul_left' hfS _).trans_eq (by ac_rfl)

theorem joint_point_factor {k m : ℕ} {chart : Chart} {hm : 2 ≤ m} {hk : m+1 ≤ k}
    (X : PointFactorInputs k m chart hm hk) (hW : MeasurableSet X.originalWindow)
    (B : ℝ) (hB : 0 ≤ B)
    (hbounded : ∀ p ∈ X.S, coefficientEuclideanNorm (zeroNormal _ p.1.1) ≤ B)
    (C : ℝ≥0∞)
    (hHaar : ∀ J g₀, subgroupHaar (activeSubgroup chart)
      (orbitCosetWindow (activeSubgroup chart) X.originalWindow J g₀
        (if chart = .null then false else true)) ≤ C) :
    volume X.good ≤
      ENNReal.ofReal (4 * (k.factorial : ℝ)^4 * B^4) * C * jointPointFactorOutput X := by
  have hcover : X.good ⊆ haarIncidence chart (rowIndex chart hm hk) '' X.S := by
    intro q hq
    obtain ⟨p,hp,hf⟩ := X.selectedFrames q hq
    exact ⟨p,hp,selectedFrame_reconstruction chart _ q p hf⟩
  exact (measure_mono hcover).trans (joint_point_factor_image X hW B hB hbounded C hHaar)

/-- Each tag may carry an arbitrarily small subset of the good endpoints of a
phase. Only the total good set needs the area lower bound. -/
theorem fixed_tag_coefficient_volume {ι : Type*} [Fintype ι] {k : ℕ}
    (E : Set (CoefficientSpace k)) (hE : MeasurableSet E)
    (G : Set (PhysicalCoordinates k)) (hG : MeasurableSet G)
    (a₀ : ℝ≥0∞) (ha₀ : a₀ ≠ 0) (haTop : a₀ ≠ ∞)
    (hgood : ∀ F ∈ E, a₀ ≤ (volume : Measure Center) {v | (F,v) ∈ G})
    (Gtag : ι → Set (PhysicalCoordinates k)) (hcover : G ⊆ ⋃ i, Gtag i)
    (M : ℝ≥0∞) (hbound : ∀ i, volume (Gtag i) ≤ M) :
    volume E ≤ (Fintype.card ι : ℝ≥0∞) * (M / a₀) := by
  rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (Or.inl ha₀) (Or.inl haTop)).2
  rw [mul_comm (volume E) a₀]
  calc
    _ ≤ volume G := good_endpoint_lower E hE G hG a₀ hgood
    _ ≤ volume (⋃ i, Gtag i) := measure_mono hcover
    _ ≤ ∑' i, volume (Gtag i) := measure_iUnion_le _
    _ ≤ (Fintype.card ι : ℝ≥0∞) * M := by
      rw [tsum_fintype]
      exact (Finset.sum_le_sum (fun i _ => hbound i)).trans_eq (by simp)

end
end PaperI.OrderMIncidence
