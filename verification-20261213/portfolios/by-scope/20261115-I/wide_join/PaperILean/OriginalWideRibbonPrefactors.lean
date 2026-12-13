import PaperILean.OriginalWideSeedGrid
import Mathlib.Data.ENNReal.Real

namespace PaperI.WideRibbon

open scoped ENNReal
noncomputable section

def wideFactorialCost (k m : ℕ) : ℕ := 4 * k.factorial^4 * (m-1).factorial^4

/-- Exact reciprocal cost of deleting the four physical graph rows, with
the normalization of I2472 and the signed ordinary determinant. -/
theorem wide_slice_inverse_bound {P H η raw : ℝ} {m p d μ : ℕ}
    (hP : 1 ≤ P) (hH : 0 < H) (hη : 0 < η) (hraw : 0 < raw)
    (hη₀ : (P^p)⁻¹ ≤ η) (hraw₀ : P^(-(d:ℝ))*H^(-(μ:ℝ)) ≤ raw) :
    (raw / (((m-1).factorial:ℝ)/η)^4)⁻¹ ≤
      (m-1).factorial^4 * (P^p)^4 * P^d * H^(μ:ℝ) := by
  have hP' : 0 < P := zero_lt_one.trans_le hP
  have hη' : η⁻¹ ≤ P^p := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (pow_pos hP' _)) hη₀
  have hraw' : raw⁻¹ ≤ P^d * H^(μ:ℝ) := by
    have h := inv_anti₀ (by positivity : 0 < P^(-(d:ℝ))*H^(-(μ:ℝ))) hraw₀
    refine h.trans_eq ?_
    rw [Real.rpow_neg hP'.le,Real.rpow_neg hH.le,Real.rpow_natCast P d]
    field_simp [hP'.ne', (Real.rpow_pos_of_pos hH (μ:ℝ)).ne']
  have hκ : ((m-1).factorial:ℝ)/η ≤ (m-1).factorial * P^p := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hη' (by positivity)
  rw [inv_div,div_eq_mul_inv]
  calc
    _ ≤ (((m-1).factorial:ℝ)*P^p)^4 * (P^d * H^(μ:ℝ)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hκ _) hraw' (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The coefficient density, Haar bound, multiplicity, and sliced inverse
determinant are paid once at each fixed wide-ribbon tag. -/
theorem wide_tag_prefactor_bound {k m p d μ Bpow haarPow fibPow : ℕ} {P H η raw B : ℝ}
    {C : ℝ≥0∞} {f : ℕ}
    (hP : 2 ≤ P) (hH : 0 < H) (hη : 0 < η) (hraw : 0 < raw) (hB : 0 ≤ B)
    (hη₀ : (P^p)⁻¹ ≤ η) (hraw₀ : P^(-(d:ℝ))*H^(-(μ:ℝ)) ≤ raw)
    (hB₀ : B ≤ P^Bpow) (hC : C ≤ ENNReal.ofReal (P^haarPow)) (hf : (f:ℝ) ≤ P^fibPow) :
    ENNReal.ofReal (4*(k.factorial:ℝ)^4*B^4) * C * (f:ℝ≥0∞) *
      ENNReal.ofReal (raw / (((m-1).factorial:ℝ)/η)^4)⁻¹ ≤
      ENNReal.ofReal (P^(wideFactorialCost k m + 4*Bpow + haarPow + fibPow + 4*p + d) * H^(μ:ℝ)) := by
  have hD := wide_slice_inverse_bound (m:=m) (le_trans (by norm_num : (1:ℝ)≤2) hP)
    hH hη hraw hη₀ hraw₀
  have hF : (wideFactorialCost k m : ℝ) ≤ P^wideFactorialCost k m := by
    have h : (wideFactorialCost k m : ℝ) ≤ (2:ℝ)^wideFactorialCost k m := by
      exact_mod_cast (Nat.lt_two_pow_self (n:=wideFactorialCost k m)).le
    exact h.trans (pow_le_pow_left₀ (by norm_num) hP _)
  rw [← ENNReal.ofReal_natCast]
  calc
    _ ≤ ENNReal.ofReal (4*(k.factorial:ℝ)^4*(P^Bpow)^4) * ENNReal.ofReal (P^haarPow) *
        ENNReal.ofReal (P^fibPow) * ENNReal.ofReal (((m-1).factorial:ℝ)^4*(P^p)^4*P^d*H^(μ:ℝ)) := by
      gcongr
    _ = ENNReal.ofReal ((wideFactorialCost k m : ℝ) *
        P^(4*Bpow+haarPow+fibPow+4*p+d) * H^(μ:ℝ)) := by
      repeat rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (_:ℝ))]
      congr 1
      simp only [wideFactorialCost,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_mul]
      ring
    _ ≤ _ := by
      rw [show wideFactorialCost k m + 4*Bpow + haarPow + fibPow + 4*p + d =
        wideFactorialCost k m + (4*Bpow + haarPow + fibPow + 4*p + d) by omega,
        pow_add P (wideFactorialCost k m) (4*Bpow+haarPow+fibPow+4*p+d)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hF (by positivity)) (by positivity))

end
end PaperI.WideRibbon
