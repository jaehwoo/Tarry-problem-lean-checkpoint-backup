import PaidFourDyadic

/-! II2956–2965. The certificate fraction is local to one dyadic
amplitude. Neither the upper scale nor a bound on the number of
occupied scales is used for the slope sum. -/
noncomputable section
open PaperI PaperII.LowDegrees Finset
namespace PaperII.Quartic

variable {A c C ε x q h K : ℝ}

theorem fraction_loss (hc : 0 < c) (hC : 0 ≤ C) (hcA : c^(-C) ≤ A)
    (hx : 1 ≤ x) (hq : c * x^(-ε) ≤ q) (hε : ε*C ≤ 1/2) :
    q^(-C) ≤ A * x^(1/2:ℝ) := by
  have hx0 : 0 < x := by linarith
  refine (Real.rpow_le_rpow_of_nonpos (mul_pos hc
    (Real.rpow_pos_of_pos hx0 (-ε))) hq (neg_nonpos.mpr hC)).trans ?_
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le, neg_mul_neg]
  exact mul_le_mul hcA (Real.rpow_le_rpow_of_exponent_le hx hε)
    (Real.rpow_nonneg hx0.le _) ((Real.rpow_pos_of_pos hc _).le.trans hcA)

theorem slope_loss (hA : 0 ≤ A) (hK : 1 ≤ K) (hx : 1 ≤ x)
    (hq : q^(-C) ≤ A * x^(1/2:ℝ)) :
    q^(-C) * (K^(-(4:ℝ)) * x^(-(9:ℝ))) ≤ A * (K^(-(3/2:ℝ)) * x^(-(8:ℝ))) := by
  have hK0 : 0 < K := by linarith
  have hx0 : 0 < x := by linarith
  refine (mul_le_mul_of_nonneg_right hq (by positivity :
    0 ≤ K^(-(4:ℝ)) * x^(-(9:ℝ)))).trans ?_
  rw [mul_assoc A, mul_left_comm (x^(1/2:ℝ)), ← Real.rpow_add hx0]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hK (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
      (by positivity) (by positivity)) hA

theorem curvature_loss (hh : 0 < h) (hK : 1 ≤ K)
    (hq : q^(-C) ≤ A * (h*K)^(1/2:ℝ)) :
    q^(-C) * (K^(-(2:ℝ)) * h^(7:ℝ)) ≤
    A * (K^(-(3/2:ℝ)) * h^(15/2:ℝ)) := by
  have hK0 : 0 < K := by linarith
  refine (mul_le_mul_of_nonneg_right hq (by positivity :
    0 ≤ K^(-(2:ℝ)) * h^(7:ℝ))).trans_eq ?_
  rw [Real.mul_rpow hh.le hK0.le]
  conv_rhs =>
    rw [show -(3/2:ℝ) = 1/2 + -2 by norm_num, show (15/2:ℝ) = 1/2 + 7 by norm_num,
      Real.rpow_add hK0, Real.rpow_add hh]
  ring

def cost (A : ℝ) : ℝ :=
  A + A^2 * dyadicSummationConstant 8 +
    A^2 * (dyadicSummationConstant (15/2) * A^(15/2:ℝ))

theorem cost_power (u : ℕ) : ∃ t : ℕ, ∀ P : ℝ, 2 ≤ P → cost (P^u) ≤ P^t := by
  let B := dyadicSummationConstant 8
  let D := dyadicSummationConstant (15/2)
  have hb : 0 < B := dyadicSummationConstant_pos _ (by norm_num)
  have hd : 0 < D := dyadicSummationConstant_pos _ (by norm_num)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1+B+D) (by norm_num : (1:ℝ) < 2)
  refine ⟨u*10+n,?_⟩
  intro P hP
  let T := P^u
  have hp : 1 ≤ P := by linarith
  have ht : 1 ≤ T := one_le_pow₀ hp
  have ht0 : 0 ≤ T := by linarith
  have h8 : T^(15/2:ℝ) ≤ T^8 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have h1 : T ≤ T^10 := le_self_pow₀ ht (by norm_num)
  have h2 : T^2 ≤ T^10 := pow_le_pow_right₀ ht (by norm_num)
  calc
    _ ≤ T^10 + T^10*B + T^2*(D*T^8) :=
      add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_right h2 hb.le))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 hd.le) (sq_nonneg _))
    _ = T^10 * (1+B+D) := by ring
    _ ≤ T^10 * P^n := mul_le_mul_of_nonneg_left
      (hn.le.trans (pow_le_pow_left₀ (by norm_num) hP n)) (by positivity)
    _ = P^(u*10+n) := by rw [pow_add,pow_mul]

#print axioms fraction_loss
#print axioms slope_loss
#print axioms curvature_loss
#print axioms cost_power
end PaperII.Quartic
