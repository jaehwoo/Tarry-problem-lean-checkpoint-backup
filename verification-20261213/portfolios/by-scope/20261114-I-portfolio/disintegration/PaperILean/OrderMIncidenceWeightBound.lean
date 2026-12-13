import PaperILean.OrderMIncidenceDensity
import PaperILean.OriginalHaarWindowPivot

/-! The incidence weight costs a power of the retained complete coefficient bound. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace PaperI.OrderMIncidence

open OrderMSlice NormalFibers

def rawCurvatureExponent (chart : Chart) (m : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (m - 1) +
    if chart = .null then Finsupp.single 1 1 + Finsupp.single 2 1 else Finsupp.single 1 2

private theorem normal_eq_repeated {k : ℕ} (m : ℕ) (J : CoefficientSpace k) :
    originalNormalPolynomial J m = repeatedPolynomialPartial 0 m (coefficientPolynomial J) := by
  induction m with
  | zero => rfl
  | succ n ih =>
      rw [originalNormalPolynomial_succ, ih, polynomialPartial_repeated]
      rfl

theorem κAt_coeff {k : ℕ} (m : ℕ) (J : CoefficientSpace k) :
    κAt m J = (m.factorial : ℝ) *
      MvPolynomial.coeff (Finsupp.single 0 m) (coefficientPolynomial J) := by
  rw [κAt, originalNormalPhase_eq_eval, normal_eq_repeated, MvPolynomial.eval_zero,
    MvPolynomial.constantCoeff_eq, coeff_repeatedPolynomialPartial]
  simp [Nat.one_ascFactorial]

theorem rawCurvatureAt_coeff {k : ℕ} (chart : Chart) (m : ℕ) (J : CoefficientSpace k) :
    rawCurvatureAt chart m J =
      (if chart = .null then 1 else 2) * ((m - 1).factorial : ℝ) *
        MvPolynomial.coeff (rawCurvatureExponent chart m) (coefficientPolynomial J) := by
  unfold rawCurvatureAt
  rw [normal_eq_repeated]
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hs : Finsupp.single (1 : Fin 3) (1 : ℕ) + Finsupp.single 1 1 = Finsupp.single 1 2 := by
    rw [← Finsupp.single_add]
  cases chart <;>
    simp [rawCurvatureExponent, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
      coeff_polynomialPartial, coeff_repeatedPolynomialPartial, Finsupp.single_apply, h1, h2,
      h12, Nat.one_ascFactorial, add_comm, add_left_comm, add_assoc, hs, mul_assoc]

private theorem abs_coeff_le_of_window {k : ℕ} (J : CoefficientSpace k) {B : ℝ}
    (hB : 0 ≤ B) (hJ : coefficientEuclideanNorm J ≤ B) (e : Fin 3 →₀ ℕ) :
    |MvPolynomial.coeff e (coefficientPolynomial J)| ≤ B := by
  classical
  by_cases hn : MvPolynomial.coeff e (coefficientPolynomial J) = 0
  · simpa only [hn, abs_zero] using hB
  · have hdeg := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)).trans
      (coefficientPolynomial_totalDegree J)
    have he : e ≠ 0 := by
      intro h
      apply hn
      rw [h]
      rw [← MvPolynomial.constantCoeff_eq]
      exact coefficientPolynomial_constantCoeff J
    have hs : 1 ≤ e.sum (fun _ n => n) := by
      apply Nat.pos_of_ne_zero
      intro h
      apply he
      ext i
      have hi := exponent_le_sum e i
      rw [h] at hi
      exact Nat.eq_zero_of_le_zero hi
    let i := (monomialIndexEquiv k).symm ⟨e, hs, hdeg⟩
    have hi : monomialExponent i = e :=
      congrArg Subtype.val ((monomialIndexEquiv k).apply_symm_apply ⟨e, hs, hdeg⟩)
    rw [← hi, coefficientPolynomial_coeff]
    exact originalHaar_coefficient_coordinate_bound J B hJ i

theorem coefficientWeight_le {k m : ℕ} (chart : Chart) (hk : m + 1 ≤ k)
    (J : CoefficientSpace k) (B : ℝ) (hB : 0 ≤ B)
    (hJ : coefficientEuclideanNorm J ≤ B) (hκ : κAt m J ≠ 0) :
    coefficientWeight chart m J ≤ ENNReal.ofReal (4 * (k.factorial : ℝ) ^ 4 * B ^ 4) := by
  have hk₀ : m ≤ k := by omega
  have hk₁ : m - 1 ≤ k := by omega
  have hmf : (m.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hk₀
  have hm'f : ((m - 1).factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hk₁
  have hf : (0 : ℝ) < (m - 1).factorial := by positivity
  have hf1 : (1 : ℝ) ≤ (m - 1).factorial := by exact_mod_cast Nat.factorial_pos (m - 1)
  have hkap : |κAt m J| ≤ (k.factorial : ℝ) * B := by
    rw [κAt_coeff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m.factorial)]
    exact mul_le_mul hmf (abs_coeff_le_of_window J hB hJ _) (abs_nonneg _) (by positivity)
  have hBn : 0 ≤ (k.factorial : ℝ) * B := by positivity
  have hcurN : |rawCurvatureAt .null m J| ≤ (k.factorial : ℝ) * B := by
    rw [rawCurvatureAt_coeff]
    simp only [if_pos, one_mul, abs_mul, abs_of_pos hf]
    exact mul_le_mul hm'f (abs_coeff_le_of_window J hB hJ _) (abs_nonneg _) (by positivity)
  have hcurG : |rawCurvatureAt .gauss m J| ≤ 2 * (k.factorial : ℝ) * B := by
    rw [rawCurvatureAt_coeff]
    have hn : Chart.gauss ≠ Chart.null := by decide
    simp only [hn, if_false, abs_mul, abs_of_pos hf, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hm'f (by norm_num))
      (abs_coeff_le_of_window J hB hJ _) (abs_nonneg _) (by positivity)
  apply ENNReal.ofReal_le_ofReal
  have hn : |κAt m J| ≠ 0 := abs_ne_zero.mpr hκ
  have hfp : (0 : ℝ) < ((m - 1).factorial : ℝ) ^ 4 := pow_pos hf _
  have hfp1 : (1 : ℝ) ≤ ((m - 1).factorial : ℝ) ^ 4 := one_le_pow₀ hf1
  cases chart
  · have he : weight .null m (κAt m J) (curvatureAt .null m J) =
        (((m - 1).factorial : ℝ) ^ 4)⁻¹ * (|κAt m J| ^ 3 * |rawCurvatureAt .null m J|) := by
      simp only [weight, curvatureAt, abs_div, abs_neg]
      field_simp
      ring
    rw [he]
    calc
      _ ≤ 1 * (|κAt m J| ^ 3 * |rawCurvatureAt .null m J|) := by
        exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hfp1) (by positivity)
      _ ≤ 1 * (((k.factorial : ℝ) * B) ^ 3 * ((k.factorial : ℝ) * B)) := by
        gcongr
      _ ≤ _ := by
        nlinarith only [show (0 : ℝ) ≤ (k.factorial : ℝ) ^ 4 * B ^ 4 by positivity]
  · have he : weight .gauss m (κAt m J) (curvatureAt .gauss m J) =
        (((m - 1).factorial : ℝ) ^ 4)⁻¹ * (|κAt m J| ^ 2 * |rawCurvatureAt .gauss m J| ^ 2) := by
      simp only [weight, curvatureAt, abs_div, abs_neg]
      rw [div_pow]
      field_simp only [hn, hfp.ne']
      ring
    rw [he]
    calc
      _ ≤ 1 * (|κAt m J| ^ 2 * |rawCurvatureAt .gauss m J| ^ 2) := by
        exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hfp1) (by positivity)
      _ ≤ 1 * (((k.factorial : ℝ) * B) ^ 2 * (2 * (k.factorial : ℝ) * B) ^ 2) := by
        gcongr
      _ = _ := by ring

end PaperI.OrderMIncidence
