import YSSlope

/-! I1641. The bound uses the tenth prepared expression, including
its exact cancellations. No comparison with a nonzero u_* is needed. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.YChart.Swap

theorem coefficient_bound {H B U V : ℝ} {u v : Gp}
    (hH : 0 < H) (hB : 1 ≤ B) (hU : 1 ≤ U)
    (hb : 1 ≤ B*|yRate u v 1|)
    (ha : H*|yRate u v 0| ≤ U) (hd : H*|u 3| ≤ V)
    (hu : ∀ i, |u i| ≤ B)
    (hv : ∀ i, H*|v i| ≤ 2*B^2*|u i|) :
    H * |numerator u v / (yRate u v 1)^3| ≤
      4*B^6*(V/H)*(1+U*V/H) := by
  have b := zero_lt_one.trans_le hB
  have h₃ := (le_div_iff₀ hH).mpr ((mul_comm _ _).le.trans hd : |u 3| *H ≤ V)
  have hv0 := (abs_nonneg _).trans h₃
  have v0 := (show 0 ≤ H*|u 3| by positivity).trans hd
  have hvi (i) : H*|v i| ≤ 2*B^3 :=
    (hv i).trans ((mul_le_mul_of_nonneg_left (hu i) (by positivity : 0 ≤ 2*B^2)).trans_eq (by ring))
  have hraw : H*|u 0| ≤ 3*B^3*U := by
    have h := abs_sub (yRate u v 0) (v 2)
    have e : yRate u v 0 - v 2 = u 0 := add_sub_cancel_right _ _
    rw [e] at h
    have h1 := mul_le_mul_of_nonneg_left h hH.le
    have h2 := le_mul_of_one_le_left (by positivity : 0 ≤ U) (one_le_pow₀ (n:=3) hB)
    have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ B^3) hU
    linarith only [h1,h2,h3,hvi 2,ha]
  have hL : H*|v 3*u 1| ≤ 2*B^3*(V/H) := by
    rw [abs_mul,← mul_assoc]
    refine (mul_le_mul (hv 3) (hu 1) (abs_nonneg _) (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*B^2)) b.le).trans_eq (by ring)
  have hM : H*|u 3*v 1| ≤ 2*B^3*(V/H) := by
    rw [abs_mul,mul_left_comm H,mul_comm |u 3|]
    exact mul_le_mul (hvi 1) h₃ (abs_nonneg _) (by positivity)
  have hR : H*|u 3*u 3*u 0| ≤ 3*B^3*(V/H)*(U*V/H) := by
    rw [abs_mul,abs_mul,mul_left_comm H]
    refine (mul_le_mul (mul_le_mul h₃ h₃ (abs_nonneg _) hv0) hraw (by positivity)
      (by positivity)).trans_eq ?_
    ring
  have main : H*|numerator u v| ≤ 4*B^3*(V/H)*(1+U*V/H) := by
    have hl := mul_le_mul_of_nonneg_left
      ((abs_sub (v 3*u 1-u 3*v 1) (u 3*u 3*u 0)).trans
        (add_le_add (abs_sub _ _) le_rfl)) hH.le
    unfold numerator
    linarith only [hl,hL,hM,hR,show 0 ≤ B^3*(V/H)*(U*V/H) by positivity]
  have hy : 0 < |yRate u v 1| :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hb) b.le
  rw [abs_div,abs_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine main.trans ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n:=3) hb)).trans_eq ?_)
  ring

#print axioms coefficient_bound
end PaperII.YChart.Swap

