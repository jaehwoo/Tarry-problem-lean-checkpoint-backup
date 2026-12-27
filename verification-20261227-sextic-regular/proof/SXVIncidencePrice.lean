import SXVReceive

/-! II1285–1301 and II1407. Absorb the logarithm of the preparation scale
into a power of that same scale. The physical middle side drops out. -/
noncomputable section
open PaperI PaperII.LowDegrees PaperII.Anchors PaperII.Quartic MeasureTheory
open scoped Classical ENNReal
namespace PaperII.SVChart

theorem printed_log {P d : ℝ} (hP : 2 ≤ P) (hd : 0 < d) (hd' : d ≤ 1) :
    1 + Real.log P + Real.log d⁻¹ ≤ P*(1 + Real.log d⁻¹) := by
  have hl := Real.log_nonneg ((one_le_inv₀ hd).mpr hd')
  have hp := Real.log_le_sub_one_of_pos (by linarith : 0 < P)
  nlinarith

theorem printed_budget {P d : ℝ} (s : ℕ) (hP : 2 ≤ P) (hd : 0 < d) (hd' : d ≤ 1) :
    (budget P d)^s ≤ P^(2*s)*(1+Real.log d⁻¹)^s := by
  have hP0 : 0 ≤ P := by linarith
  have hlo := zero_le_one.trans (lg_one hP hd hd')
  refine (pow_le_pow_left₀ (mul_nonneg hP0 hlo)
    (mul_le_mul_of_nonneg_left (printed_log hP hd hd') hP0) s).trans_eq ?_
  rw [mul_pow,mul_pow,two_mul,pow_add]
  ring

theorem printed_price {C p P Λ d d₂ : ℝ} (u w : ℕ)
    (hC : 0 ≤ C) (hP : 2 ≤ P) (hΛ : 0 ≤ Λ) (hd : 0 < d) (hd' : d ≤ 1) :
    price C u w p P Λ d d₂ 0 ≤ C*P^(u+w)*Λ^(p-1)*(1+Real.log d⁻¹)^w := by
  rw [price,neg_zero,Real.rpow_zero,mul_one]
  have hP0 : 0 ≤ P := by linarith
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (lg_one hP hd hd')) (printed_log hP hd hd') w)
    (by positivity : 0 ≤ C*P^u*Λ^(p-1))).trans_eq ?_
  rw [mul_pow,pow_add]
  ring

theorem printed_bound {κ : Type} [Fintype κ] {B : κ → Matrix (Fin 3) (Fin 3) ℝ}
    {e : CoefficientSpace 6 → κ → Prop} {S : Set (CoefficientSpace 6)}
    {C p P Λ d d₂ : ℝ} {u w : ℕ}
    (hC : 0 ≤ C) (hP : 2 ≤ P) (hΛ : 0 ≤ Λ) (hd : 0 < d) (hd' : d ≤ 1)
    (h : Dominated (vol B) e S p (price C u w p P Λ d d₂ 0))
    (b : κ → ℝ) (hb : ∀ j, 0 ≤ b j) :
    (∫⁻ Y in S, (ENNReal.ofReal (∑ j, if e Y j then b j * |(B j).det| else 0))^p
      ∂coefficientMeasure 6) ≤
    ENNReal.ofReal (C*P^(u+w)*Λ^(p-1)*(1+Real.log d⁻¹)^w *
      ∑ j, b j^p * |(B j).det|^(p-126)) := by
  have h' := DChart.dom_mono (fun j => abs_nonneg ((B j).det))
    (printed_price u w hC hP hΛ hd hd') h
  have h'' := h'.estimate b hb
  rw [show chi 6 = 126 by decide,Nat.cast_ofNat] at h''
  exact h''

#print axioms printed_log
#print axioms printed_budget
#print axioms printed_price
#print axioms printed_bound
end PaperII.SVChart
