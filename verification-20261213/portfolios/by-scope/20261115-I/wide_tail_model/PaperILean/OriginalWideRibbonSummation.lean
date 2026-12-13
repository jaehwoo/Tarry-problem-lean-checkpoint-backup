import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Paper I I2528–2530 and I2550. The exact finite dyadic height set includes
both one and the endpoint when the largest permitted height is dyadic. -/

noncomputable section
namespace PaperI.WideRibbon
open scoped BigOperators ENNReal

def dyadicHeights (S : ℝ) : Finset ℕ :=
  Finset.range (⌊Real.log S / (2 * Real.log 2)⌋₊ + 1)

theorem mem_dyadicHeights {S : ℝ} (hS : 1 ≤ S) (j : ℕ) :
    j ∈ dyadicHeights S ↔ (2 : ℝ)^j ≤ Real.sqrt S := by
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 2 * Real.log 2 := by positivity
  rw [dyadicHeights, Finset.mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff (div_nonneg (Real.log_nonneg hS) hden.le),
    le_div_iff₀ hden, ← Real.log_le_log_iff (by positivity : 0 < (2 : ℝ)^j)
      (Real.sqrt_pos.2 hSpos), Real.log_pow, Real.log_sqrt hSpos.le]
  constructor <;> intro h <;> nlinarith only [h]

theorem card_dyadicHeights_le {S : ℝ} (hS : 1 ≤ S) :
    ((dyadicHeights S).card : ℝ) ≤ 1 + Real.log S := by
  have hlog : 0 ≤ Real.log S := Real.log_nonneg hS
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2 : ℝ))
    exact (show (1/2:ℝ) ≤ 1-2⁻¹ by norm_num).trans h
  have hden : 0 < 2 * Real.log 2 := by linarith
  have hdiv : Real.log S / (2 * Real.log 2) ≤ Real.log S := by
    rw [div_le_iff₀ hden]
    exact le_mul_of_one_le_right hlog (by linarith)
  rw [dyadicHeights, Finset.card_range, Nat.cast_add, Nat.cast_one]
  have hFloor := Nat.floor_le (div_nonneg hlog hden.le)
  linarith only [hdiv,hFloor]

theorem wide_height_weight_le {S H : ℝ} (A B : ℝ)
    (hS : 1 ≤ S) (hH : 1 ≤ H) (hWide : H ≤ Real.sqrt S) :
    (S / H) ^ (-A) * H ^ (-B) ≤ S ^ (-min A ((A+B)/2)) := by
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  rw [Real.div_rpow hSpos.le hHpos.le, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub hHpos,
    show -B - -A = A-B by ring]
  by_cases h : A≤B
  · rw [min_eq_left (by linarith : A ≤ (A+B)/2)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hSpos.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hH (sub_nonpos.mpr h))
  · rw [min_eq_right (by linarith : (A+B)/2 ≤ A)]
    calc
      _ ≤ S ^ (-A) * (Real.sqrt S) ^ (A-B) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hHpos.le hWide (by linarith)) (Real.rpow_nonneg hSpos.le _)
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hSpos.le, ← Real.rpow_add hSpos]
        congr 1
        ring

theorem original_wide_ribbon_dyadic_sum {S K : ℝ} (A B : ℝ)
    (hS : 1 ≤ S) (hK : 0 ≤ K) (v : ℕ → ℝ≥0∞)
    (hv : ∀ j ∈ dyadicHeights S, v j ≤ ENNReal.ofReal
      (K * (S / (2:ℝ)^j) ^ (-A) * ((2:ℝ)^j) ^ (-B))) :
    (∑ j ∈ dyadicHeights S, v j) ≤
      ENNReal.ofReal (K * (1+Real.log S) * S ^ (-min A ((A+B)/2))) := by
  let U := K * S ^ (-min A ((A+B)/2))
  have hU : 0 ≤ U := mul_nonneg hK (Real.rpow_nonneg (by linarith) _)
  have hBound (j : ℕ) (hj : j ∈ dyadicHeights S) : v j ≤ ENNReal.ofReal U := by
    refine (hv j hj).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (wide_height_weight_le A B hS
      (one_le_pow₀ (by norm_num)) ((mem_dyadicHeights hS j).mp hj)) hK
  calc
    _ ≤ ∑ _j ∈ dyadicHeights S, ENNReal.ofReal U := Finset.sum_le_sum hBound
    _ = ENNReal.ofReal (((dyadicHeights S).card : ℝ) * U) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hU)]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (1 + Real.log S) * U := mul_le_mul_of_nonneg_right (card_dyadicHeights_le hS) hU
        _ = _ := by dsimp [U]; ring

end PaperI.WideRibbon
