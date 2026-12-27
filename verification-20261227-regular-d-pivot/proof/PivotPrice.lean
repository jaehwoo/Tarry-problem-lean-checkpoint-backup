import DBorel

/-! II793, II798. Remove the extra log P from both accounting bounds
while keeping the side exponent and all weights unchanged. -/
noncomputable section
open PaperI PaperI.Incidence PaperII.Anchors PaperII.Quartic PaperII.LowDegrees
open scoped Classical ENNReal
namespace PaperII.DChart.Pivot

variable {P d d₂ Λ C p γ : ℝ}

theorem log_side (hP : 2 ≤ P) (hd : 0 < d) (hd' : d ≤ 1) :
    lg P d ≤ P * (1+Real.log d⁻¹) := by
  have h := Real.log_nonneg ((one_le_inv₀ hd).mpr hd')
  unfold lg
  nlinarith [Real.log_le_sub_one_of_pos (show 0 < P by linarith)]

theorem volume_side (s : ℕ) (hP : 2 ≤ P) (hd : 0 < d) (hd' : d ≤ 1) :
    (budget P d)^s ≤ P^(s+s) * (1+Real.log d⁻¹)^s := by
  have hp : 0 < P := by linarith
  have hl := lg_one hP hd hd'
  refine (pow_le_pow_left₀ (mul_nonneg hp.le (zero_le_one.trans hl))
    (mul_le_mul_of_nonneg_left (log_side hP hd hd') hp.le) s).trans_eq ?_
  rw [pow_add,mul_pow,mul_pow,mul_assoc]

theorem printed_moment {κ : Type} [Fintype κ] {vol : κ → ℝ}
    {sub : CoefficientSpace 4 → κ → Prop} {S : Set (CoefficientSpace 4)}
    (u w : ℕ) (hC : 0 ≤ C) (hP : 2 ≤ P) (hΛ : 0 ≤ Λ)
    (hd : 0 < d) (hd' : d ≤ 1) (hd₂ : 0 < d₂)
    (hv : ∀ j, 0 ≤ vol j) (h : Dominated vol sub S p (price C u w p P Λ d d₂ γ)) :
    Estimate vol sub S p (C * P^(u+w) * Λ^(p-1) * (1+Real.log d⁻¹)^w * d₂^(-γ)) := by
  have hp : 0 < P := by linarith
  refine (dom_mono hv ?_ h).estimate
  unfold price
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd₂.le _)
  have hL := zero_le_one.trans (lg_one hP hd hd')
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL (log_side hP hd hd') w)
    (show 0 ≤ C * P^u * Λ^(p-1) by positivity)).trans_eq ?_
  rw [mul_pow,pow_add]
  ring

#print axioms log_side
#print axioms volume_side
#print axioms printed_moment
end PaperII.DChart.Pivot
