import AMesh
import DBandDisplacement

/-! Exact parabolic and cubic prices and a summable majorant.
One power of the displacement product is retained in the denominator
in exchange for one power of H on each side. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

open PaperII.DChart (index geo geo_nonneg geo_power geo_sum)
open Finset

variable {H U W B : ℝ}

theorem prices (hh : 0 < H) (hu : 0 < U) (hw : 0 < W) :
    (U*W ≤ H → Weight H U W false = (H^54)⁻¹ * U^6*W^3) ∧
    (H ≤ U*W → Weight H U W true = (H^25)⁻¹ * (U^35)⁻¹ * (W^21)⁻¹) := by
  constructor
  · intro h
    simp only [Weight,Bool.false_eq_true,if_false,max_eq_left h]
    field_simp
    ring
  · intro h
    simp only [Weight,if_true,max_eq_right h]
    field_simp
    ring

theorem sum_majorant {large : Bool} (hH : 1 ≤ H) (hb : 1 ≤ B)
    (hU : 1 ≤ U) (hW : 1 ≤ W)
    (hr : if large then H ≤ U*W else U*W ≤ B*H) :
    Weight H U W large ≤ B^13 * (H^45)⁻¹ * U⁻¹ * W⁻¹ := by
  have hh := zero_lt_one.trans_le hH
  have hu := zero_lt_one.trans_le hU
  have hw := zero_lt_one.trans_le hW
  cases large
  · have hs : U*W ≤ B*H := hr
    have hm : max H (U*W) ≤ B*H := max_le (le_mul_of_one_le_left hh.le hb) hs
    have hm0 := hh.trans_le (le_max_left H (U*W))
    calc
      _ = ((U*W)^7 * (max H (U*W))^6) * (H^60)⁻¹ * U⁻¹ * W⁻¹ * (W^3)⁻¹ := by
        simp only [Weight,Bool.false_eq_true,if_false]
        field_simp
        ring
      _ ≤ ((B*H)^7 * (B*H)^6) * (H^60)⁻¹ * U⁻¹ * W⁻¹ * 1 := by
        have hz := inv_le_one_of_one_le₀ (one_le_pow₀ (n:=3) hW)
        exact mul_le_mul (by gcongr) hz (by positivity) (by positivity)
      _ = B^13 * (H^47)⁻¹ * U⁻¹ * W⁻¹ := by field_simp; ring
      _ ≤ _ := by
        have hlow := one_div_le_one_div_of_le (pow_pos hh 45) (pow_le_pow_right₀ hH (by decide : 45 ≤ 47))
        simp only [one_div] at hlow
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlow (by positivity)) (by positivity)) (by positivity)
  · have hs : H ≤ U*W := hr
    rw [(prices hh hu hw).2 hs]
    have h' := one_div_le_one_div_of_le (pow_pos hh 20)
      (pow_le_pow_left₀ hh.le hs 20)
    simp only [one_div] at h'
    have hu' := inv_le_one_of_one_le₀ (one_le_pow₀ (n:=14) hU)
    have hb' := one_le_pow₀ (n:=13) hb
    calc
      _ = (H^25)⁻¹ * ((U*W)^20)⁻¹ * (U^14)⁻¹ * U⁻¹ * W⁻¹ := by field_simp; ring
      _ ≤ (H^25)⁻¹ * (H^20)⁻¹ * B^13 * U⁻¹ * W⁻¹ := by
        have hu'' := hu'.trans hb'
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left h' (by positivity)) hu'' (by positivity)
            (by positivity)) (by positivity)) (by positivity)
      _ = _ := by field_simp; ring_nf; simp

#print axioms prices
#print axioms sum_majorant
end PaperII.AChart
