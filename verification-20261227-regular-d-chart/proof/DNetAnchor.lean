import CurveAnchor

/-! II790–793. Apply the representative comparison to an arbitrary
restricted event, without enlarging it to the entire regular assignment. -/
noncomputable section
open Set MeasureTheory PaperI PaperI.GlobalChart PaperI.FollowLabel PaperI.OriginalNets
namespace PaperII.DChart

theorem restricted_anchor {k : ℕ} {ℓ : Fin 3 → ℝ} {g : Gp} {c : PhysicalSpace}
    {A B : Matrix (Fin 3) (Fin 3) ℝ} (hf : IncFrame.Data ℓ c B g A)
    (U : Set (CoefficientSpace k)) :
    coefficientMeasure k (affineCoefficientMap k c B '' U) ≤
      ENNReal.ofReal ((8:ℝ)^(chi k)) * coefficientMeasure k (representative ℓ g '' U) := by
  have h8 : |A.det| ≤ 8 := by
    have hu := isUnit_iff_ne_zero.mpr hf.det
    have he : B = (Matrix.diagonal ℓ * originalUpperLinearMatrix g) * A := by
      rw [← hf.linear,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]
    have h := hf.ratio
    rw [he,Matrix.det_mul,Matrix.det_mul,IncFrame.upper_det,mul_one,abs_mul,mul_comm] at h
    exact le_of_mul_le_mul_right h (abs_pos.mpr (IncFrame.diag_pos hf.pos).ne')
  have hmap : Measure.map (affineCoefficientMap k 0 A⁻¹) (coefficientMeasure k) =
      ENNReal.ofReal (|A.det|^(chi k)) • coefficientMeasure k := by
    have hd : A⁻¹.det ≠ 0 := by
      rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
      exact inv_ne_zero hf.det
    have h := AllDim.map_affineCoefficientMeasure 3 k 0 A⁻¹ hd
    rw [AllDim.Original.affineCoefficientMap_abs_det_original, AllDim.chi_three,
        AllDim.coefficientMeasure_three, AllDim.affineCoefficientMap_three,
        Matrix.det_nonsing_inv,Ring.inverse_eq_inv,abs_inv,inv_pow,inv_inv] at h
    exact h
  have hsub : affineCoefficientMap k c B '' U ⊆
      affineCoefficientMap k 0 A⁻¹ ⁻¹' (representative ℓ g '' U) := by
    rintro _ ⟨Q,hQ,rfl⟩
    rw [mem_preimage,affineCoefficientMap_comp,Matrix.mulVec_zero,add_zero,hf.linear,← hf.center]
    exact ⟨Q,hQ,rfl⟩
  have h : Continuous (affineCoefficientMap k 0 A⁻¹) :=
    (affineCoefficientMap k 0 A⁻¹).continuous_of_finiteDimensional
  refine (measure_mono hsub).trans ((Measure.le_map_apply h.measurable.aemeasurable _).trans ?_)
  rw [hmap,Measure.smul_apply]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) h8 _)) (zero_le _)

#print axioms restricted_anchor
end PaperII.DChart
