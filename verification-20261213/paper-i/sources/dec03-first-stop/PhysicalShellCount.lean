import RegularHalfArcStop
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace RegularIntervalPreparation

/-- The exact base-two cutoff in the first-hit theorem implies the manuscript's
physical logarithmic cost. The physical constant is absorbed in the fixed exponent `K`
(as permitted by `P ≥ 2`). Logarithms in this explicit inequality have base two. -/
theorem physical_shell_count {M P d : ℝ} (K N : ℕ) (hM : 0 ≤ M)
    (hP : 1 ≤ P) (hd : 0 < d) (hd1 : d ≤ 1) (hphys : M ≤ P^K * d⁻¹)
    (hN : N ≤ (⌈(1+M)*M⌉₊).log2 + 1) :
    (N : ℝ) ≤ 3 + 2 * K * Real.logb 2 P + 2 * Real.logb 2 d⁻¹ := by
  let A := P^K * d⁻¹
  have hd' : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr hd1
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP) hd'
  have hp2 : (1:ℝ) < 2 := by norm_num
  have posP : 0 < P := zero_lt_one.trans_le hP
  let m := ⌈(1+M)*M⌉₊
  have hle : (m : ℝ) ≤ 4*A^2 := by
    have hm := Nat.ceil_lt_add_one (show 0 ≤ (1+M)*M by positivity)
    have hprod := mul_le_mul (add_le_add_left (show M ≤ A from hphys) 1) (show M ≤ A from hphys) hM (by linarith : 0 ≤ 1+A)
    change (⌈(1+M)*M⌉₊ : ℝ) ≤ _
    nlinarith [sq_nonneg (A-1)]
  have small : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (4*A^2) := by
    by_cases hz : m = 0
    · simpa [hz] using Real.logb_nonneg hp2 (show 1 ≤ 4*A^2 by nlinarith [sq_nonneg (A-1)])
    · exact Real.logb_le_logb_of_le hp2 (by exact_mod_cast Nat.pos_of_ne_zero hz) hle
  have hlog : Real.logb 2 (4*A^2) = 2 + 2*((K:ℝ) * Real.logb 2 P + Real.logb 2 d⁻¹) := by
    rw [Real.logb_mul (by norm_num) (by positivity : A^2 ≠ 0), Real.logb_pow, show (4:ℝ) = 2^2 by norm_num,
      Real.logb_pow, Real.logb_self_eq_one hp2, show A = P^K * d⁻¹ from rfl,
      Real.logb_mul (pow_ne_zero _ posP.ne') (inv_ne_zero hd.ne'), Real.logb_pow]
    norm_num
  have hc : (N : ℝ) ≤ (Nat.log 2 m : ℕ) + (1:ℝ) := by
    rw [Nat.log2_eq_log_two] at hN
    exact_mod_cast hN
  have hn := Real.natLog_le_logb m 2
  norm_num only [Nat.cast_ofNat] at hn
  linarith

#print axioms physical_shell_count
end RegularIntervalPreparation
