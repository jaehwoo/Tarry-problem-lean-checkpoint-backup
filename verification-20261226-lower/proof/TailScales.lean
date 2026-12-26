import PaperILean.CoarseLinearTail
import PaperILean.TensorFrameBounds
/-!
Paper II, II226–230, II286, II590 and II661–664.
The free variable W is the value of L_R. The proofs are uniform over W ≥ 1.
-/
open PaperI
noncomputable section
namespace PaperII.AdaptiveTail

def lam (K W C₀ : ℝ) := K⁻¹ / (C₀ * W^2)
def eta (K : ℝ) := K ^ (-(1:ℝ)/3)
def small (K : ℝ) := K ^ ((1:ℝ)/4)
def target (K W : ℝ) := K ^ ((1:ℝ)/12) / W
def cutoff (K u : ℝ) := if eta K < u then K else small K

theorem eta_pos {K : ℝ} (hK : 0 < K) : 0 < eta K :=
  Real.rpow_pos_of_pos hK _
theorem target_pos {K W : ℝ} (hK : 0 < K) (hW : 0 < W) : 0 < target K W :=
  div_pos (Real.rpow_pos_of_pos hK _) hW

theorem root_eq {K W C₀ : ℝ} (hK : 0 < K) (hW : 0 < W) (hc : 0 < C₀) :
    Real.sqrt (lam K W C₀) * Real.sqrt C₀ = K ^ (-(1:ℝ)/2) / W := by
  rw [lam, Real.sqrt_div (inv_nonneg.mpr hK.le), Real.sqrt_mul hc.le,
      Real.sqrt_sq hW.le, Real.sqrt_inv, Real.sqrt_eq_rpow K, neg_div,
      Real.rpow_neg hK.le]
  have hp := Real.sqrt_pos_of_pos hc
  field_simp
  ring

theorem low_scale {K W C₀ : ℝ} (hK : 0 < K) (hW : 0 < W) (hc : 0 < C₀) :
    target K W * eta K = Real.sqrt (lam K W C₀) * Real.sqrt C₀ * small K := by
  rw [root_eq hK hW hc, target, eta, small, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← Real.rpow_add hK, ← Real.rpow_add hK]
  norm_num

theorem high_scale {K W C₀ : ℝ} (hk : 1 ≤ K) (hW : 0 < W) (hc : 0 < C₀) :
    target K W ≤ Real.sqrt (lam K W C₀) * Real.sqrt C₀ * K := by
  have hK : 0 < K := zero_lt_one.trans_le hk
  rw [root_eq hK hW hc, target, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hW.le
  calc
    _ ≤ K ^ (-(1:ℝ)/2 + 1) := Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
    _ = _ := by rw [Real.rpow_add hK, Real.rpow_one]

theorem cutoff_min {K : ℝ} (hk : 1 ≤ K) (u : ℝ) : small K ≤ cutoff K u := by
  unfold cutoff
  split
  · exact (Real.rpow_le_rpow_of_exponent_le hk (show (1:ℝ)/4 ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one K)
  · exact le_rfl

/-- The normalized minimum-frame cubic norm is v, the selected norm is u.
    b is the lower radius coefficient (c_* / C_rad). -/
theorem cutoff_compatible {K W C₀ u v A M r b : ℝ}
    (hk : 1 ≤ K) (hW : 0 < W) (hc : 0 < C₀)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hr : 0 < r) (hb : 0 < b)
    (hrel : v ≤ A * u) (hmax : v ≤ M)
    (hrad : b * Real.sqrt (lam K W C₀) ≤ r * (eta K + v)) :
    target K W ≤ ((1 + M + A) * Real.sqrt C₀ / b) * (r * cutoff K u) := by
  have hK := zero_lt_one.trans_le hk
  have hs := Real.sqrt_pos_of_pos hc
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  unfold cutoff
  split
  · have hη : eta K ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num)
    have h := hrad.trans (mul_le_mul_of_nonneg_left
      (show eta K + v ≤ 1 + M + A by linarith) hr.le)
    calc
      _ ≤ Real.sqrt (lam K W C₀) * Real.sqrt C₀ * K * b :=
        mul_le_mul_of_nonneg_right (high_scale hk hW hc) hb.le
      _ = (b * Real.sqrt (lam K W C₀)) * (Real.sqrt C₀ * K) := by ring
      _ ≤ (r * (1 + M + A)) * (Real.sqrt C₀ * K) :=
        mul_le_mul_of_nonneg_right h (mul_nonneg hs.le hK.le)
      _ = _ := by ring
  · rename_i hu
    have he := eta_pos hK
    have hl : 0 < small K := Real.rpow_pos_of_pos hK _
    have hv := hrel.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hu) hA)
    have h := hrad.trans (mul_le_mul_of_nonneg_left
      (show eta K + v ≤ (1 + M + A) * eta K by
         nlinarith only [hv, mul_nonneg hM he.le]) hr.le)
    apply le_of_mul_le_mul_right _ he
    calc
      _ = (b * Real.sqrt (lam K W C₀)) * (Real.sqrt C₀ * small K) := by
        rw [mul_right_comm, low_scale hK hW hc]
        ring
      _ ≤ (r * ((1 + M + A) * eta K)) * (Real.sqrt C₀ * small K) :=
        mul_le_mul_of_nonneg_right h (mul_nonneg hs.le hl.le)
      _ = _ := by ring

theorem threshold {K T : ℝ} (ht : 0 ≤ T) (hk : T^4 ≤ K) : T ≤ small K := by
  calc
    _ = (T ^ (4:ℕ)) ^ ((1:ℝ)/4) := by
      rw [← Real.rpow_natCast_mul ht]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hk (by norm_num : (0:ℝ) ≤ 1 / 4)

theorem radius_le_one {K W C₀ r D : ℝ} (hK : 0 < K) (hW : 1 ≤ W) (hc : 0 < C₀)
    (hd : 0 < D) (hk : (D / Real.sqrt C₀)^6 ≤ K)
    (hrad : r ≤ D * Real.sqrt (lam K W C₀) / eta K) :
    r ≤ 1 := by
  have hw := zero_lt_one.trans_le hW
  have hs := Real.sqrt_pos_of_pos hc
  have h : D / Real.sqrt C₀ ≤ K ^ ((1:ℝ)/6) := by
    calc
      _ = ((D / Real.sqrt C₀) ^ (6:ℕ)) ^ ((1:ℝ)/6) := by
        rw [← Real.rpow_natCast_mul (div_nonneg hd.le hs.le)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hk (by norm_num : (0:ℝ) ≤ 1 / 6)
  apply hrad.trans
  rw [div_le_iff₀ (eta_pos hK), one_mul]
  calc
    _ = (D / Real.sqrt C₀) * (Real.sqrt (lam K W C₀) * Real.sqrt C₀) := by
      field_simp
      exact mul_assoc _ _ _
    _ ≤ K ^ ((1:ℝ)/6) * (Real.sqrt (lam K W C₀) * Real.sqrt C₀) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = eta K / W := by
      rw [root_eq hK hw hc, ← mul_div_assoc, ← Real.rpow_add hK, eta]
      norm_num
    _ ≤ _ := div_le_self (eta_pos hK).le hW

#print axioms cutoff_compatible
#print axioms radius_le_one
#print axioms threshold
end PaperII.AdaptiveTail
