import RateSixPoint

/-! II5166–5169. Measurable outer covers keep the coefficient estimate
at the original fixed label. The summation ranges over all aspects. -/
noncomputable section
open scoped ENNReal Classical
open PaperI MeasureTheory Finset
namespace PaperII.RateSix

abbrev Bin := ℕ → ℕ → ℕ → Set (CoefficientSpace 6)

def term (B : Bin) (q : ℝ) (r n t : ℕ) (F : CoefficientSpace 6) : ℝ≥0∞ :=
  ENNReal.ofReal (charge q r n) *
    ((toMeasurable (coefficientMeasure 6) (B r n t)).indicator (1 : CoefficientSpace 6 → ℝ≥0∞)) F

def envelope (B : Bin) (q : ℝ) (F : CoefficientSpace 6) : ℝ≥0∞ :=
  ∑' r, ∑' n, ∑' t, term B q r n t F

theorem term_meas (B : Bin) (q : ℝ) (r n t : ℕ) : Measurable (term B q r n t) :=
  measurable_const.mul (measurable_const.indicator (measurableSet_toMeasurable _ _))

theorem envelope_meas (B : Bin) (q : ℝ) : Measurable (envelope B q) :=
  Measurable.ennreal_tsum (fun r => Measurable.ennreal_tsum
    (fun n => Measurable.ennreal_tsum (term_meas B q r n)))

theorem covered (B : Bin) (q : ℝ) (r n t : ℕ) (F : CoefficientSpace 6) (h : F ∈ B r n t) :
    ENNReal.ofReal (charge q r n) ≤ envelope B q F := by
  have hx : term B q r n t F = ENNReal.ofReal (charge q r n) := by
    rw [term,Set.indicator_of_mem (subset_toMeasurable (coefficientMeasure 6) _ h),
      Pi.one_apply,mul_one]
  unfold envelope
  rw [← hx]
  exact le_trans (ENNReal.le_tsum (f := fun a => term B q r n a F) t)
    (le_trans (ENNReal.le_tsum (f := fun i => ∑' a, term B q r i a F) n)
      (ENNReal.le_tsum r))

theorem term_price (q : ℝ) (r n t : ℕ) :
    charge q r n * tail r n t =
      factor (-(1/2)) r * (factor (-(513/4-q)) n * factor (-(1/4)) t) := by
  unfold charge tail
  rw [show -(1/2:ℝ) = 1/2 + (-1) by norm_num,
    show -(513/4-q) = q + (-(513/4)) by ring]
  unfold factor
  rw [Real.rpow_add (by positivity : 0 < (2:ℝ)^r),
      Real.rpow_add (by positivity : 0 < (2:ℝ)^n)]
  ring

theorem geo_sum {z : ℝ} (hz : 0 < z) :
    ∑' i, ENNReal.ofReal (factor (-z) i) = ENNReal.ofReal (geo z) := by
  have h := geometric hz
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (factor_pos _ i).le) h.1,h.2]

theorem anchor {B : Bin} {Z q : ℝ} (hZ : 0 ≤ Z) (hq : q < 513/4)
    (hb : ∀ r n t, coefficientMeasure 6 (B r n t) ≤ ENNReal.ofReal (Z * tail r n t)) :
    (∫⁻ F, envelope B q F ∂coefficientMeasure 6) ≤
      ENNReal.ofReal (Z * (geo (1/2) * (geo (513/4-q) * geo (1/4)))) := by
  let μ := coefficientMeasure 6
  have h₁ (r n t) :
      (∫⁻ F, term B q r n t F ∂μ) ≤ ENNReal.ofReal Z *
        (ENNReal.ofReal (factor (-(1/2)) r) * (ENNReal.ofReal (factor (-(513/4-q)) n) *
          ENNReal.ofReal (factor (-(1/4)) t))) := by
    unfold term μ
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator_one (measurableSet_toMeasurable _ _),measure_toMeasurable]
    apply le_trans (mul_le_mul_left' (hb r n t) _)
    have hc : 0 ≤ charge q r n := mul_nonneg (factor_pos _ _).le (factor_pos _ _).le
    rw [← ENNReal.ofReal_mul hc,mul_left_comm (charge q r n),term_price,ENNReal.ofReal_mul hZ,
      ENNReal.ofReal_mul (factor_pos _ _).le, ENNReal.ofReal_mul (factor_pos _ _).le]
  have ht (r n) := Measurable.ennreal_tsum (term_meas B q r n)
  have hn (r) := Measurable.ennreal_tsum (ht r)
  unfold envelope
  rw [lintegral_tsum (fun r => (hn r).aemeasurable)]
  simp_rw [lintegral_tsum (fun n => (ht _ n).aemeasurable),
    lintegral_tsum (fun t => (term_meas B q _ _ t).aemeasurable)]
  refine le_trans (ENNReal.tsum_le_tsum (fun r => ENNReal.tsum_le_tsum
    (fun n => ENNReal.tsum_le_tsum (h₁ r n)))) ?_
  simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
  rw [geo_sum (by norm_num : (0:ℝ)<1/4),geo_sum (by linarith : 0<513/4-q),
    geo_sum (by norm_num : (0:ℝ)<1/2),ENNReal.ofReal_mul hZ,
    ENNReal.ofReal_mul (geo_pos (by norm_num : (0:ℝ)<1/2)).le,
    ENNReal.ofReal_mul (geo_pos (by linarith : 0<513/4-q)).le]

#print axioms term_meas
#print axioms envelope_meas
#print axioms covered
#print axioms term_price
#print axioms geo_sum
#print axioms anchor
end PaperII.RateSix
