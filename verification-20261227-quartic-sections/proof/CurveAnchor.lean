import IncFrameData
import IncFrameVolume
import FollowLabelJoint

/-! II5149–5163. Return to the original fixed coefficient frame.
The bounded right factor compares fixed-frame volumes even for a
selected subset whose image is measured by outer measure. -/
noncomputable section
open Set MeasureTheory RegularIntervalPreparation
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.FollowLabel PaperI.SharpUnion
namespace PaperII.CurveSection

variable {k : ℕ} {ℓ : Fin 3 → ℝ} {c : PhysicalSpace} {A B : Matrix (Fin 3) (Fin 3) ℝ} {g : Gp}

private theorem right_det (hf : IncFrame.Data ℓ c B g A) : |A.det| ≤ 8 := by
  have hu := isUnit_iff_ne_zero.mpr hf.det
  have he : B = (Matrix.diagonal ℓ * originalUpperLinearMatrix g) * A := by
    rw [← hf.linear,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]
  have h := hf.ratio
  rw [he,Matrix.det_mul,Matrix.det_mul,IncFrame.upper_det,mul_one,abs_mul,mul_comm] at h
  exact le_of_mul_le_mul_right h (abs_pos.mpr (IncFrame.diag_pos hf.pos).ne')

private theorem right_character (hf : IncFrame.Data ℓ c B g A) :
    Measure.map (affineCoefficientMap k 0 A⁻¹) (coefficientMeasure k) =
      ENNReal.ofReal (|A.det|^(chi k)) • coefficientMeasure k := by
  have hd : A⁻¹.det ≠ 0 := by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hf.det
  have h := AllDim.map_affineCoefficientMeasure 3 k 0 A⁻¹ hd
  rw [AllDim.Original.affineCoefficientMap_abs_det_original, AllDim.chi_three,
      AllDim.coefficientMeasure_three, AllDim.affineCoefficientMap_three,
      Matrix.det_nonsing_inv,Ring.inverse_eq_inv,abs_inv,inv_pow,inv_inv] at h
  exact h

theorem anchor_volume {r N : ℕ} {K M U D : ℝ}
    {F : ∀ b : Five k, Family b K M r N U} (R : Universal F D)
    {κ ρ : Type} (q : κ → ρ) (d : ρ → Fin 3 → ℝ) (x : κ → Gp) (j : κ)
    (hf : IncFrame.Data (d (q j)) c B (x j) A) (e : Option ℕ)
    {E : Set (CoefficientSpace k)} (hE : E ⊆ phases R q d x j e) :
    coefficientMeasure k (affineCoefficientMap k c B '' E) ≤
      ENNReal.ofReal ((8:ℝ)^(chi k)) * coefficientMeasure k (Fixed R (d (q j)) (x j) e) := by
  rw [phase_eq] at hE
  have hsub : affineCoefficientMap k c B '' E ⊆
      affineCoefficientMap k 0 A⁻¹ ⁻¹' Fixed R (d (q j)) (x j) e := by
    rintro _ ⟨Q,hQ,rfl⟩
    rw [mem_preimage,affineCoefficientMap_comp,Matrix.mulVec_zero,add_zero,hf.linear,← hf.center]
    exact hE hQ
  have h : Continuous (affineCoefficientMap k 0 A⁻¹) :=
    (affineCoefficientMap k 0 A⁻¹).continuous_of_finiteDimensional
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply h.measurable (fixed R _ _ _).1,right_character hf,
      Measure.smul_apply]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (right_det hf) _)) (zero_le _)

#print axioms anchor_volume
end PaperII.CurveSection
