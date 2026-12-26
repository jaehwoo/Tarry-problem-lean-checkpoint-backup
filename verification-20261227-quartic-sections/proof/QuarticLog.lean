import PaidFourPrice

/-! The original-frame curve bound in II875–878 includes a permitted
logarithmic factor. Enlarge only the accounting parameter, after the
physical selection and the common assignments have been fixed. -/
noncomputable section
open PaperI PaperII.LowDegrees
namespace PaperII.Quartic
def lg (P d : ℝ) := 1+Real.log P+Real.log d⁻¹
def budget (P d : ℝ) := P * lg P d

variable {P d : ℝ}

theorem lg_one (hP : 2 ≤ P) (hd : 0 < d) (hd' : d ≤ 1) : 1 ≤ lg P d := by
  unfold lg
  linarith [Real.log_nonneg (show 1 ≤ P by linarith),
    Real.log_nonneg ((one_le_inv₀ hd).mpr hd')]

theorem budget_ge (hP : 2 ≤ P) (hd : 0 < d) (hd' : d ≤ 1) : P ≤ budget P d :=
  le_mul_of_one_le_right (by linarith) (lg_one hP hd hd')

theorem price_log {C Λ p d₂ γ : ℝ} (m n : ℕ) (hC : 0 ≤ C)
    (hP : 2 ≤ P) (hd : 0 < d) (hd' : d ≤ 1) (hΛ : 0 ≤ Λ) (hd₂ : 0 < d₂) :
    price C m n p (budget P d) Λ d d₂ γ ≤
      price (C*2^n) m (m+n) p P Λ d d₂ γ := by
  have hL := lg_one hP hd hd'
  have hL0 : 0 < lg P d := zero_lt_one.trans_le hL
  have hP0 : 0 < P := by linarith
  have hQ := hP.trans (budget_ge hP hd hd')
  have hlo := lg_one hQ hd hd'
  have hlog : lg (budget P d) d ≤ 2*lg P d := by
    change 1+Real.log (P*lg P d)+Real.log d⁻¹ ≤ _
    rw [Real.log_mul hP0.ne' hL0.ne']
    have hl := Real.log_le_sub_one_of_pos hL0
    unfold lg at hl ⊢
    linarith
  change C*(budget P d)^m*Λ^(p-1)*lg (budget P d) d^n*d₂^(-γ) ≤
    C*2^n*P^m*Λ^(p-1)*lg P d^(m+n)*d₂^(-γ)
  have h0 : 0 ≤ budget P d := by linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hlo) hlog n)
    (show 0 ≤ C*(budget P d)^m*Λ^(p-1) by positivity))
    (Real.rpow_nonneg hd₂.le (-γ))).trans_eq ?_
  rw [budget,mul_pow,mul_pow,pow_add]
  ring

theorem double_cost (t m b : ℕ) (A p γ : ℝ)
    (hA : 0 < A) (hp : 1 < p) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, ∃ r n : ℕ, 0 < C ∧ ∀ P Λ d₁ d₂ : ℝ,
      2 ≤ P → 0 ≤ Λ → 0 < d₁ → d₁ ≤ 1 → 0 < d₂ → d₂ ≤ 1 →
      let Q := budget P d₁
      let X := (Q^t*Λ*(Q^m*lg Q d₁^m))^(p-1) *
          (Q^t*(A*Q^b*d₂^(-γ)))
      (2:ℝ)^(p-1)*(X+X) ≤ price C r n p P Λ d₁ d₂ γ := by
  obtain ⟨C,r,n,hC,h⟩ := combined_price t m b A 1 p γ hA one_pos hp hγ
  refine ⟨2*(C*2^n),r,r+n,by positivity,?_⟩
  intro P Λ d₁ d₂ hP hΛ hd hd' hd₂ hd₂' Q X
  have hQ : 2 ≤ Q := hP.trans (budget_ge hP hd hd')
  have hQ0 : 0 ≤ Q := by linarith
  have hL := lg_one hQ hd hd'
  have hL0 := zero_le_one.trans hL
  have hb : (2:ℝ)^(p-1)*X ≤ price (C*2^n) r (r+n) p P Λ d₁ d₂ γ := by
    refine le_trans ?_ (price_log r n hC.le hP hd hd' hΛ hd₂)
    refine le_trans ?_ (h Q Λ d₁ d₂ hQ hΛ hd hd' hd₂ hd₂')
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_add_of_nonneg_right
    change 0 ≤ 1*(Q^t*lg Q d₁^t*(Q^t*Λ))^(p-1)*(Q^t*Q^t)
    positivity
  rw [mul_add]
  exact (add_le_add hb hb).trans_eq (by unfold price; ring)

#print axioms budget_ge
#print axioms price_log
#print axioms double_cost
end PaperII.Quartic
