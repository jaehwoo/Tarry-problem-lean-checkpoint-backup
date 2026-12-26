import PaidSetup
import RateSixData

/-! II5170–5172. Common price of the two positive contributions.
Only the polynomial and logarithm powers are rounded upwards. -/
noncomputable section
namespace PaperII.LowDegrees

private theorem common_power {P L Λ x p : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L)
    (hΛ : 0 ≤ Λ) (hp : 1 < p) (u : ℕ) (hx : 0 ≤ x)
    (h : x ≤ (P*L)^u * Λ) :
    x^(p-1) ≤ P^(u*⌈p-1⌉₊) * L^(u*⌈p-1⌉₊) * Λ^(p-1) := by
  have hpl := one_le_mul_of_one_le_of_one_le hP hL
  refine (Real.rpow_le_rpow hx h (sub_nonneg.mpr hp.le)).trans ?_
  rw [Real.mul_rpow (pow_nonneg (zero_le_one.trans hpl) _) hΛ,
    pow_mul,pow_mul,← mul_pow,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hΛ _)
  rw [← Real.rpow_natCast ((P*L)^u) ⌈p-1⌉₊]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hpl) (Nat.le_ceil _)

theorem combined_price (t m b : ℕ) (A Z p γ : ℝ)
    (hA : 0 < A) (hZ : 0 < Z) (hp : 1 < p) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, ∃ a n : ℕ, 0 < C ∧ ∀ P Λ d₁ d₂ : ℝ,
      2 ≤ P → 0 ≤ Λ → 0 < d₁ → d₁ ≤ 1 → 0 < d₂ → d₂ ≤ 1 →
      let L := 1+Real.log P+Real.log d₁⁻¹
      let D := P^t*Λ
      let M := P^t*L^t
      let Q := P^m*L^m
      let W := P^t
      (2:ℝ)^(p-1)*((D*Q)^(p-1)*(W*(A*P^b*d₂^(-γ))) + Z*(M*D)^(p-1)*(W*W)) ≤
        price C a n p P Λ d₁ d₂ γ := by
  let u := t+(m+t)
  let n := u*⌈p-1⌉₊
  refine ⟨(2:ℝ)^(p-1)*(A+Z),n+t+(b+t),n,by positivity,?_⟩
  intro P Λ d₁ d₂ hP hΛ hd₁ hd₁' hd₂ hd₂' L D M Q W
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hL : 1 ≤ L := by
    unfold L
    linarith [Real.log_nonneg hP1, Real.log_nonneg ((one_le_inv₀ hd₁).mpr hd₁')]
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hD : 0 ≤ D := by unfold D; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hd : 1 ≤ d₂^(-γ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd₂ hd₂' (neg_nonpos.mpr hγ)
  let T := P^n * L^n * Λ^(p-1)
  have hT : 0 ≤ T := by unfold T; positivity
  have hq : (D*Q)^(p-1) ≤ T := by
    apply common_power hP1 hL hΛ hp u (mul_nonneg hD hQ)
    rw [show D*Q = P^(t+m)*L^m*Λ by unfold D Q; rw [pow_add]; ring, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ hP1 (show t+m ≤ u by unfold u; omega))
        (pow_le_pow_right₀ hL (show m ≤ u by unfold u; omega))
        (by positivity) (by positivity)) hΛ
  have hm : (M*D)^(p-1) ≤ T := by
    apply common_power hP1 hL hΛ hp u (mul_nonneg hM hD)
    rw [show M*D = P^(t+t)*L^t*Λ by unfold D M; rw [pow_add]; ring, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ hP1 (show t+t ≤ u by unfold u; omega))
        (pow_le_pow_right₀ hL (show t ≤ u by unfold u; omega))
        (by positivity) (by positivity)) hΛ
  have hbb : P^b ≤ P^(b+t) := pow_le_pow_right₀ hP1 (by omega)
  have hww : W ≤ P^(b+t) * d₂^(-γ) :=
    (pow_le_pow_right₀ hP1 (show t ≤ b+t by omega)).trans
      (le_mul_of_one_le_right (by positivity) hd)
  calc
    _ ≤ (2:ℝ)^(p-1) * (T*(W*(A*P^(b+t)*d₂^(-γ))) +
        Z*T*(W*(P^(b+t)*d₂^(-γ)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · exact mul_le_mul hq (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbb hA.le) (by positivity)) hW) (by positivity) hT
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hm hZ.le)
          (mul_le_mul_of_nonneg_left hww hW) (by positivity) (by positivity)
    _ = _ := by
      unfold price
      rw [pow_add P (n+t) (b+t),pow_add P n t]
      unfold T W L
      ring

#print axioms combined_price
end PaperII.LowDegrees
