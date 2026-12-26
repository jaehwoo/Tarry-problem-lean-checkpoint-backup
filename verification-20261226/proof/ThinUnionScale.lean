import PaperILean.CommonNullFamily

/-! I906–918 and I1123–1130. A common local scale with m=P, τ=1 and
M=P^5. The cubic defect attains its endpoint at P=2 and maximal δ. -/
noncomputable section
namespace PaperI.Incidence
open CommonNullAssignment CorridorBands

theorem null_local_scale {P δ : ℝ} (ratePow : ℕ) (hp : 2 ≤ P) (hd : 0 ≤ δ)
    (he : δ ≤ (P^(ratePow+7))⁻¹) :
    OriginalNullLocalScaleInput P P 1 (P^5) δ (1/4) 2 (1/4) 0 3 1 1 0 ratePow 2 1 := by
  have hp0 : 0 < P := by linarith
  have hp1 : 1 ≤ P := by linarith
  have hp4 : 16 ≤ P^4 :=
    (show (16:ℝ) ≤ 2^4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hp _)
  have hδ : P^ratePow * δ ≤ (P^7)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ P^ratePow)).trans_eq ?_
    rw [pow_add,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  have hc : P^ratePow * δ * P^3 ≤ 1/16 := by
    refine (mul_le_mul_of_nonneg_right hδ (by positivity : 0 ≤ P^3)).trans ?_
    rw [show (7:ℕ) = 4+3 by rfl,pow_add,mul_inv,mul_assoc,inv_mul_cancel₀ (by positivity),
      mul_one,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp4
  have hf : P^ratePow * δ * (2*P) ≤ Real.log 2 := by
    have hp2 : (2:ℝ) ≤ P^2 := by nlinarith
    have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    have hm : 2*P ≤ P^3 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hp2 hp0.le
    exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ P^ratePow * δ)).trans
      (hc.trans (by norm_num at hl; linarith))
  refine ⟨hp,by simp,by simp,hp1,by norm_num,le_rfl,?_,?_,?_,?_,?_,?_,?_,hd,?_,hf,hc,
    by norm_num,le_rfl,le_rfl,?_⟩
  · norm_num
    nlinarith
  · simpa [widthCutoff] using hp
  · norm_num [widthCutoff]
  · norm_num
  · simp
  · rw [pow_one,inv_mul_cancel₀ hp0.ne']
  · rw [pow_succ]
    linarith only [hp,mul_le_mul_of_nonneg_right hp4 hp0.le]
  · exact he.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hp1))
  · rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
    exact (show (6:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hp _)

#print axioms null_local_scale
end PaperI.Incidence
