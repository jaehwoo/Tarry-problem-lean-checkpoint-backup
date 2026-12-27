import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! II916–945. The m-state minors cost m−1 independent sample nets.
The last multiplier in the nonordered prices is one common anchor cost. -/
noncomputable section
namespace PaperII.FChart

variable {H U v r B : ℝ}

theorem charge_corner (hH : 0 < H) :
    (H^55)⁻¹ * (H^2)^4 * H^2 = (H^45)⁻¹ := by
  field_simp
  ring

theorem charge_short_cubic (hH : 0 < H) (hU : 0 < U) :
    (H^54*U^14)⁻¹ * (H^2*U^3)^4 * H^2 = (H^44)⁻¹ * (U^2)⁻¹ := by
  field_simp
  ring

theorem charge_long_cubic (hH : 0 < H) (hU : 0 < U) :
    (H^35*U^35)⁻¹ * (H*U^4)^3 = (H^32)⁻¹ * (U^23)⁻¹ := by
  field_simp
  ring

theorem charge_mixed (hH : 0 < H) (hU : 0 < U) (v : ℝ) :
    (H^55)⁻¹ * (H^2*v^2*U)^4 * (H^2*v/U) = (H^45)⁻¹ * v^9 * U^3 := by
  field_simp
  ring

theorem charge_short_parabolic (hH : 0 < H) (hU : 0 < U) (hv : 0 < v) :
    (H^35*v^31)⁻¹ * (H^2*v^2*U)^3 * (H^2*v/U) = (H^27)⁻¹ * (v^24)⁻¹ * U^2 := by
  field_simp
  ring

theorem charge_long_parabolic (hH : 0 < H) (hv : 0 < v) (U : ℝ) :
    (H^35*v^31)⁻¹ * (H*v^2*U^2)^3 = (H^32)⁻¹ * (v^25)⁻¹ * U^6 := by
  field_simp
  ring

theorem charge_terminal_cubic (hH : 0 < H) (hU : 0 < U) (hr : 0 < r) :
    (H^6*r^29*U^35)⁻¹ * (r^3*U^4/H^2)^3 = (H^12)⁻¹ * (r^20)⁻¹ * (U^23)⁻¹ := by
  field_simp
  ring

theorem charge_terminal_bound (hH : 0 < H) (hU : 0 < U) (hr : 0 < r)
    (hB : 0 < B) (hru : H^2/B ≤ r*U) :
    (H^12)⁻¹ * (r^20)⁻¹ * (U^23)⁻¹ ≤ B^20 * (H^52)⁻¹ * (U^3)⁻¹ := by
  calc
    _ = (H^12)⁻¹ * ((r*U)^20)⁻¹ * (U^3)⁻¹ := by
      field_simp
      ring
    _ ≤ (H^12)⁻¹ * ((H^2/B)^20)⁻¹ * (U^3)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hru 20)) (by positivity))
          (by positivity)
    _ = _ := by
      field_simp
      ring

#print axioms charge_corner
#print axioms charge_short_cubic
#print axioms charge_long_cubic
#print axioms charge_mixed
#print axioms charge_short_parabolic
#print axioms charge_long_parabolic
#print axioms charge_terminal_cubic
#print axioms charge_terminal_bound
end PaperII.FChart
